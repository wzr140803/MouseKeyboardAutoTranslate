import os
import sys
import re
import json
import time
import threading
import tempfile
import logging
import ctypes as _ctypes
from typing import Dict, List, Any, Optional, Callable, Tuple

# Windows DPI 感知：让所有组件（pyautogui / pynput）统一到物理像素坐标系
try:
    _ctypes.windll.user32.SetProcessDPIAware()
except Exception:
    pass


def get_resource_path(relative_path: str) -> str:
    """获取资源文件的绝对路径（支持 PyInstaller onefile / --onedir / 开发环境）
    
    逻辑：
      开发环境 → 脚本所在目录
      打包环境 → 先看 exe 所在目录（用户运行时写入的方案/截图存这里），
                 找不到再 fallback sys._MEIPASS（PyInstaller 解压的只读 datas）
                 都没有 → 返回 exe 目录下期望的路径（调用方自行 os.makedirs）
    """
    if getattr(sys, 'frozen', False):
        base_exe_dir = os.path.dirname(sys.executable)
        exe_dir_target = os.path.join(base_exe_dir, relative_path)
        if os.path.exists(exe_dir_target):
            return exe_dir_target
        # exe 目录没有 → 看 _MEIPASS（打包进来的只读资源）
        meipass = getattr(sys, '_MEIPASS', None)
        if meipass is not None:
            meipass_target = os.path.join(meipass, relative_path)
            if os.path.exists(meipass_target):
                return meipass_target
        # 都没有 → 返回 exe 目录期望路径（让调用方去创建）
        return exe_dir_target
    else:
        return os.path.join(os.path.dirname(os.path.abspath(__file__)), relative_path)


# --- PyInstaller onefile 首次启动：把打包进 _MEIPASS 的 schemes/screenshots 拷贝到 exe 旁边 ---
# 原因：onefile 每次解压到新临时目录，_MEIPASS 里的 schemes 只读且会丢
if getattr(sys, 'frozen', False):
    import shutil as _shutil
    _meipass = getattr(sys, '_MEIPASS', None)
    _exe_dir = os.path.dirname(sys.executable)
    if _meipass is not None:
        for _dir in ('schemes', 'screenshots'):
            _src = os.path.join(_meipass, _dir)
            _dst = os.path.join(_exe_dir, _dir)
            if os.path.isdir(_src) and not os.path.exists(_dst):
                try:
                    _shutil.copytree(_src, _dst)
                except Exception:
                    # 静默失败：主程序不能因为拷贝失败而崩
                    pass


# 确保logs目录存在
log_dir = get_resource_path('logs')
if not os.path.exists(log_dir):
    os.makedirs(log_dir)

# 创建日志记录器
logger = logging.getLogger(__name__)
logger.setLevel(logging.INFO)

# 避免重复添加handler
if not logger.handlers:
    # 创建文件处理器
    file_handler = logging.FileHandler(os.path.join(log_dir, 'app.log'), encoding='utf-8')
    file_handler.setLevel(logging.INFO)
    
    # 创建格式器
    formatter = logging.Formatter('%(asctime)s - %(levelname)s - %(message)s', datefmt='%Y-%m-%d %H:%M:%S')
    file_handler.setFormatter(formatter)
    
    # 添加处理器到记录器
    logger.addHandler(file_handler)
    
    # 同时输出到控制台
    console_handler = logging.StreamHandler()
    console_handler.setLevel(logging.INFO)
    console_handler.setFormatter(formatter)
    logger.addHandler(console_handler)

import pyautogui
import pyperclip
import winsound
from pynput import keyboard as _pkbd, mouse as _pmouse
from PIL import Image
from PySide2.QtCore import Qt, QEvent, QCoreApplication, QTimer, Signal, QTime, QDate, QUrl
from PySide2.QtGui import QKeySequence, QFont, QTextOption, QFontMetrics, QColor, QDesktopServices, QTextCursor, QIcon, QPixmap
from PySide2.QtWidgets import (
    QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout,
    QLabel, QPushButton, QLineEdit, QComboBox, QCheckBox,
    QRadioButton, QTextEdit, QPlainTextEdit, QGroupBox, QFrame, QScrollArea,
    QMessageBox, QInputDialog, QFileDialog, QTableWidget, QTableWidgetItem,
    QDialog, QTabWidget, QDialogButtonBox, QMenu, QListWidget,
    QSystemTrayIcon,
    QTimeEdit, QDateEdit, QButtonGroup, QSpinBox, QSlider
)



# 直接导入openpyxl，确保在需要时可以使用
from openpyxl import load_workbook, Workbook


# =========================================================
# Recorder v2 · 全局鼠标键盘录制器
# 功能：pynput mouse + keyboard 监听 → 防抖 + 智能合并 → step 数据结构
# 依赖：已有的 pynput、ctypes（文件顶部）、time、logging
# =========================================================

class Recorder:
    """全局鼠标键盘录制器

    状态机：idle / recording / paused
    事件来源：pynput.mouse.Listener + pynput.keyboard.Listener
    输出：self.parent.steps 兼容的 Dict
    所有 UI 更新通过 QCoreApplication.postEvent(QEvent.User + 200) 投递到主线程
    """

    # —— 状态常量 ——
    STATE_IDLE = 'idle'
    STATE_RECORDING = 'recording'
    STATE_PAUSED = 'paused'

    # —— 默认防抖阈值（可通过 setters 运行时修改）——
    _default_MOVE_DIST_THRESHOLD = 5      # px
    _default_MOVE_TIME_THRESHOLD = 200    # ms
    _default_KEY_GAP = 200                # ms，超过就 flush key buffer
    _default_DOUBLE_CLICK_MS = 400        # 两次 click 同坐标同按键 < 此阈值 → 合并为双击

    # —— 全局时间戳（类变量，KeymouseGo 风格）——
    # -1 表示"未初始化 / pause 后重置"，下一个事件 delay=0
    _global_last_ts = -1

    # —— 不进 step 的单个键（系统级键）——
    IGNORED_KEY_STRINGS = {
        'key.alt_l', 'key.alt_r',
        'key.cmd', 'key.cmd_r', 'key.cmd_l',
        'key.print_screen', 'key.scroll_lock', 'key.caps_lock', 'key.num_lock',
    }

    # —— 立即转为 key_press 的功能键 ——
    IMMEDIATE_KEYS = {
        'space', 'enter', 'tab', 'backspace', 'delete',
        'up', 'down', 'left', 'right',
        'home', 'end', 'page_up', 'page_down', 'escape',
        'f1', 'f2', 'f3', 'f4', 'f5', 'f6', 'f7', 'f8', 'f9', 'f10', 'f11', 'f12',
    }

    # —— modifiers 排序优先级（保证 hotkey step 顺序可读）——
    MODIFIER_PRIORITY = {'ctrl': 0, 'alt': 1, 'shift': 2, 'win': 3}

    # —— pynput key 字符串 → 标准修饰键名 映射 ——
    MODIFIER_NORMALIZE = {
        'ctrl_l': 'ctrl', 'ctrl_r': 'ctrl',
        'alt_l': 'alt', 'alt_r': 'alt', 'alt_gr': 'alt',
        'shift_l': 'shift', 'shift_r': 'shift',
        'cmd': 'win', 'cmd_l': 'win', 'cmd_r': 'win',
        # 保险起见：万一 pynput 在某些平台给 win_l / win_r
        'win': 'win', 'win_l': 'win', 'win_r': 'win',
    }

    # —— ASCII 控制字符 (0x01-0x1A) → 对应的 Ctrl+字母 键名 ——
    # pynput 在 Windows 下按住 Ctrl 按字母，有时返回底层控制码而不是 'key.X'
    # 同时在显示/加载旧 scheme 时也需要这张表反向解码
    CONTROL_CHAR_MAP = {
        0x01: 'a', 0x02: 'b', 0x03: 'c', 0x04: 'd', 0x05: 'e',
        0x06: 'f', 0x07: 'g', 0x08: 'backspace', 0x09: 'tab', 0x0a: 'enter',
        0x0b: 'k', 0x0c: 'l', 0x0d: 'enter', 0x0e: 'n', 0x0f: 'o',
        0x10: 'p', 0x11: 'q', 0x12: 'r', 0x13: 's', 0x14: 't',
        0x15: 'u', 0x16: 'v', 0x17: 'w', 0x18: 'x', 0x19: 'y',
        0x1a: 'z', 0x1b: 'escape',
        0x1c: '\\', 0x1d: ']', 0x1e: '^', 0x1f: '_',
    }

    @staticmethod
    def _decode_key_display(raw):
        """把 step 里可能存有的控制字符解码为可读键名（用于显示和加载 scheme 时）
        兼容两种情况：
        1. 旧 scheme / 显示端直接拿到 chr(0x16) 这种单字符
        2. 可能存的是 repr 字符串 '\\x16'
        """
        if raw is None:
            return ''
        # 情况 1：就是一个 chr(0x16) 这样的控制字符
        if isinstance(raw, str) and len(raw) == 1:
            code = ord(raw)
            if code < 32 or code == 127:
                mapped = Recorder.CONTROL_CHAR_MAP.get(code)
                if mapped is not None:
                    return mapped
        # 情况 2：存的是字符串 '\\x16' 这种形式（极少见但保险）
        if isinstance(raw, str) and len(raw) == 4 and raw.startswith('\\x'):
            try:
                code = int(raw[2:], 16)
                mapped = Recorder.CONTROL_CHAR_MAP.get(code)
                if mapped is not None:
                    return mapped
            except ValueError:
                pass
        return raw

    # —— 控制热键（会被忽略，不会录制进去）——
    CONTROL_HOTKEYS = [
        ['ctrl', 'alt', 'r'],   # 开始
        ['ctrl', 'alt', 's'],   # 停止
        ['ctrl', 'alt', 'p'],   # 暂停/继续
    ]

    # —— 额外忽略的组合（IME 切换等）——
    IGNORED_COMBOS = [
        {'ctrl', 'space'},      # 中英文切换
        {'alt', 'shift'},       # 输入法切换
        {'win', 'd'},           # 显示桌面
        {'win', 'tab'},         # 任务视图
        {'alt', 'tab'},         # 切窗口
        {'ctrl', 'alt', 'del'}, # 系统安全选项
    ]

    def __init__(self, parent):
        self.parent = parent
        self.state = self.STATE_IDLE

        # —— 可运行时修改的阈值（从默认值拷贝）——
        self.move_dist_threshold = self._default_MOVE_DIST_THRESHOLD
        self.move_time_threshold = self._default_MOVE_TIME_THRESHOLD
        self.key_gap = self._default_KEY_GAP
        self.double_click_ms = self._default_DOUBLE_CLICK_MS

        # —— 内部状态 ——
        self._last_mouse_pos = None    # (x, y)
        self._last_mouse_t = 0         # ms
        self._key_buffer = []          # list[str]
        self._last_key_t = 0           # ms
        self._modifiers_down = set()   # {'ctrl', 'alt', 'shift'}
        self._keys_pool = set()        # 修饰键堆积池（防 3+ 修饰键误触）
        # —— 双击合并用的 pending 状态 ——
        self._pending_click = None
        # —— 拖动录制状态：鼠标按下后的按住 + 移动 + 松开完整序列 ——
        self._drag_state = None        # {'button', 'start_xy', 'start_t', 'start_moved': bool}

        # —— 监听器实例 ——
        self._ml = None
        self._kl = None
        self._side_hook = None         # pyWinhook 低级钩子（侧键 X1/X2）
        self._t0 = None
        self._recorded_count = 0

        # —— Windows 左右手鼠标适配（读注册表）——
        self._swap_mouse_buttons = False
        try:
            if sys.platform == 'win32':
                from winreg import QueryValueEx, OpenKey, HKEY_CURRENT_USER, KEY_READ
                key = OpenKey(HKEY_CURRENT_USER, r'Control Panel\Mouse', 0, KEY_READ)
                self._swap_mouse_buttons = QueryValueEx(key, 'SwapMouseButtons')[0] == '1'
        except Exception:
            self._swap_mouse_buttons = False

    # —— 阈值 setter（P3 可配置）——
    def set_move_dist_threshold(self, px):
        self.move_dist_threshold = max(1, int(px))

    def set_move_time_threshold(self, ms):
        self.move_time_threshold = max(0, int(ms))

    def set_key_gap(self, ms):
        self.key_gap = max(50, int(ms))

    def set_double_click_ms(self, ms):
        self.double_click_ms = max(100, int(ms))

    # ============================================
    # 公共接口
    # ============================================
    def start(self):
        if self.state != self.STATE_IDLE:
            return
        self.state = self.STATE_RECORDING
        self._t0 = time.time()
        self._recorded_count = 0
        self._last_mouse_pos = None
        self._key_buffer.clear()
        self._modifiers_down.clear()
        self._keys_pool.clear()
        self._pending_click = None
        self._drag_state = None
        Recorder._global_last_ts = -1    # ← 全局时间戳重置（第一个事件 delay=0）

        # —— DPI 自检 ——
        try:
            physical_w = _ctypes.windll.user32.GetSystemMetrics(0)
            pg_w = pyautogui.size()[0]
            if physical_w != pg_w:
                logger.warning(
                    f"Recorder: DPI 可能不匹配 — 物理宽 {physical_w} vs pyautogui {pg_w}"
                )
        except Exception:
            pass

        # —— 启动监听器 ——
        try:
            self._ml = _pmouse.Listener(
                on_move=self._safe(self._on_mouse_move),
                on_click=self._safe(self._on_mouse_click),
                on_scroll=self._safe(self._on_mouse_scroll),
            )
            self._kl = _pkbd.Listener(
                on_press=self._safe(self._on_key_press),
                on_release=self._safe(self._on_key_release),
            )
            self._ml.daemon = True
            self._kl.daemon = True
            self._ml.start()
            self._kl.start()
            # —— P1-3: Windows 下挂侧键低级钩子（pyWinhook WH_MOUSE_LL）——
            self._start_side_button_hook()
        except Exception as e:
            logger.error(f"Recorder 启动失败: {e}")
            self._post_event('recorder_error', msg=f"录制器启动失败: {e}\n请以管理员身份运行或关闭杀毒软件后重试")
            self.state = self.STATE_IDLE
            return

        self._post_event('state_changed', state='recording')
        logger.info("Recorder 启动成功")

    def stop(self):
        if self.state == self.STATE_IDLE:
            return
        self._flush_key_buffer()
        self._commit_pending_click()
        try:
            if self._ml: self._ml.stop()
            if self._kl: self._kl.stop()
        except Exception:
            pass
        self._stop_side_button_hook()
        self._ml = None
        self._kl = None
        self.state = self.STATE_IDLE
        Recorder._global_last_ts = -1     # ← 全局时间戳重置
        self._post_event('state_changed', state='idle')
        logger.info(f"Recorder 停止，共 {self._recorded_count} 条 step")

    def pause(self):
        if self.state != self.STATE_RECORDING:
            return
        self._flush_key_buffer()
        self._commit_pending_click()
        self.state = self.STATE_PAUSED
        Recorder._global_last_ts = -1     # ← pause 时重置，恢复后首个事件 delay=0
        self._post_event('state_changed', state='paused')

    def resume(self):
        if self.state != self.STATE_PAUSED:
            return
        self.state = self.STATE_RECORDING
        # 注意：resume 后 _global_last_ts 已是 -1（pause 时设置），
        # 首个事件在 _add_step 里会得到 delay=0，不会把 pause 时间算进去
        self._post_event('state_changed', state='recording')

    def get_state(self):
        return self.state

    def get_duration(self):
        if self._t0 is None:
            return 0.0
        return round(time.time() - self._t0, 2)

    # ============================================
    # 安全包装器（所有监听器回调都过 try/except，防止 listener 静默死亡）
    # ============================================
    @staticmethod
    def _safe(fn):
        def _wrapped(*args, **kwargs):
            try:
                return fn(*args, **kwargs)
            except Exception as e:
                logger.warning(f"Recorder 回调异常 [{fn.__name__}]: {e}")
        return _wrapped

    # ============================================
    # 内部回调（子线程运行）
    # ============================================
    def _on_mouse_move(self, x, y, injected=False):
        if injected: return          # ← P0-1: 过滤回放注入事件
        if self.state != self.STATE_RECORDING:
            return
        ix, iy = int(x), int(y)
        now_ms = int(time.time() * 1000)

        # —— 拖动中（有按下的按钮）→ 记录 move 轨迹，不直接发 mouse_move step ——
        if self._drag_state is not None:
            self._drag_state['end_xy'] = (ix, iy)
            self._drag_state['end_t'] = now_ms
            self._drag_state['moved'] = True
            # 同时更新 last_mouse_pos（供后续单击判断用）
            self._last_mouse_pos = (ix, iy)
            self._last_mouse_t = now_ms
            return  # 拖动期间不产生 mouse_move step，留待拖动完成时统一生成 drag step

        self._commit_pending_click()  # 有新事件来，先把待决的 click 提交
        # 防抖：距离 + 时间双重阈值（改为实例属性，P3 可配置）
        if self._last_mouse_pos is not None:
            dx = abs(ix - self._last_mouse_pos[0])
            dy = abs(iy - self._last_mouse_pos[1])
            if (dx + dy < self.move_dist_threshold
                    and now_ms - self._last_mouse_t < self.move_time_threshold):
                return
        self._last_mouse_pos = (ix, iy)
        self._last_mouse_t = now_ms
        step = {'type': 'mouse_move', 'x': ix, 'y': iy}
        self._add_step(step)

    def _on_mouse_click(self, x, y, button, pressed, injected=False):
        if injected: return          # ← P0-1: 过滤回放注入事件
        if self.state != self.STATE_RECORDING:
            return

        now_ms = int(time.time() * 1000)
        ix, iy = int(x), int(y)

        btn_map = {
            _pmouse.Button.left: 'left',
            _pmouse.Button.right: 'right',
            _pmouse.Button.middle: 'middle',
        }
        btn = btn_map.get(button, 'left')

        # —— P2-4: 左右手鼠标交换适配（从注册表读取的 _swap_mouse_buttons）——
        if self._swap_mouse_buttons and btn in ('left', 'right'):
            btn = 'right' if btn == 'left' else 'left'

        # —— 按住 / 松开 切换 ——
        if pressed:
            # —— 新按下：只在坐标明显变了（不是双击的同一位置）时才 commit pending ——
            # 如果坐标和 pending 一样 → 这是双击的第二下，保留 pending 等 release 时合并
            if self._pending_click is not None:
                pc = self._pending_click
                if pc['button'] != btn or abs(pc['x'] - ix) > 5 or abs(pc['y'] - iy) > 5:
                    self._commit_pending_click()
            self._drag_state = {
                'button': btn,
                'start_xy': (ix, iy),
                'start_t': now_ms,
                'end_xy': (ix, iy),
                'end_t': now_ms,
                'moved': False,
            }
            self._last_mouse_pos = (ix, iy)
            self._last_mouse_t = now_ms
            return

        # —— 松开 ——
        drag = self._drag_state
        self._drag_state = None

        if drag is None:
            return  # 不在拖动状态，忽略（可能是初始状态的偶发 release）

        # 确保按下和松开用的同一个按键
        if drag['button'] != btn:
            return

        # —— 没移动过 → 这不是拖动，而是 click ——
        if not drag['moved']:
            # 和 pending_click 的双击合并逻辑一致（但现在 pending 已空）
            click_step = {'type': 'mouse_click', 'button': btn, 'click_type': '单击'}
            if not (self._last_mouse_pos and self._last_mouse_pos == (ix, iy)):
                self._add_step({'type': 'mouse_move', 'x': ix, 'y': iy})
            self._last_mouse_pos = (ix, iy)
            # 仍然做一个短时间窗口的双击合并
            pending = self._pending_click
            if (pending is not None
                    and pending['button'] == btn
                    and pending['x'] == ix
                    and pending['y'] == iy
                    and now_ms - pending['time_ms'] < self.double_click_ms):
                pending['step']['click_type'] = '双击'
                self._commit_pending_click()
            else:
                self._pending_click = {
                    'step': click_step,
                    'button': btn,
                    'x': ix,
                    'y': iy,
                    'time_ms': now_ms,
                }
            return

        # —— 有移动过 → 生成 drag step ——
        sx, sy = drag['start_xy']
        ex, ey = drag['end_xy']
        # 先移动到起点（如果 last_mouse_pos 不在起点）
        if not (self._last_mouse_pos and self._last_mouse_pos == (sx, sy)):
            self._add_step({'type': 'mouse_move', 'x': sx, 'y': sy})
        # 生成 drag step
        drag_step = {
            'type': 'mouse_drag',
            'button': btn,
            'start_x': sx,
            'start_y': sy,
            'end_x': ex,
            'end_y': ey,
            'duration_ms': drag['end_t'] - drag['start_t'],
        }
        self._add_step(drag_step)
        self._last_mouse_pos = (ex, ey)
        self._last_mouse_t = now_ms

    def _on_mouse_scroll(self, x, y, dx, dy, injected=False):
        if injected: return          # ← P0-1: 过滤回放注入事件
        if self.state != self.STATE_RECORDING:
            return
        self._commit_pending_click()  # 有新事件来，先把待决的 click 提交
        direction = 'up' if dy > 0 else 'down'
        step = {'type': 'scroll', 'direction': direction, 'amount': abs(dy) or 3}
        self._add_step(step)

    def _on_key_press(self, key, injected=False):
        if injected: return          # ← P0-1: 过滤回放注入事件
        if self.state != self.STATE_RECORDING:
            return
        self._commit_pending_click()  # 有键盘事件来，先把待决的 click 提交
        key_str = str(key).replace("'", "").lower()
        # —— 系统级键直接忽略 ——
        if key_str in self.IGNORED_KEY_STRINGS:
            return
        key_name = self._normalize_key(key_str)
        if key_name is None:
            return  # 未识别的控制字符，跳过

        # —— 更新 modifiers + 修饰键堆积池 ——
        if key_name in ('ctrl', 'alt', 'shift', 'win'):
            self._modifiers_down.add(key_name)
            self._keys_pool.add(key_name)
            # —— P2-5: 修饰键 ≥3 时丢弃整个事件（防误触 Ctrl+Alt+Shift+Win 这类组合）——
            if len(self._keys_pool) >= 3:
                return
            return  # 修饰键本身不进 step

        # —— 如果没有修饰键、也不是功能键、但按键被映射到了控制字符对应的特殊键（如 Ctrl+H → backspace），
        #    那这个按键很可能是组合键触发的，此时 modifiers 应该不为空
        # —— 构造当前的完整组合 ——
        current_combo_set = set(self._modifiers_down) | {key_name}
        current_combo_sorted = sorted(current_combo_set)

        # —— 录制控制热键 → 触发父窗口动作（不录进 step）——
        for i, ctrl in enumerate(self.CONTROL_HOTKEYS):
            if current_combo_sorted == sorted(ctrl):
                action = ['start', 'stop', 'toggle_pause'][i]
                self._post_event('recorder_action', action=action)
                return

        # —— 系统级组合 → 忽略 ——
        for ignored in self.IGNORED_COMBOS:
            if ignored.issubset(current_combo_set):
                return

        # —— 有 modifiers 同时按下 → hotkey step ——
        if self._modifiers_down:
            self._flush_key_buffer()  # 先 flush 可能残留的字符 buffer
            mods = sorted(self._modifiers_down, key=lambda m: self.MODIFIER_PRIORITY.get(m, 99))
            keys = mods + [key_name]
            step = {'type': 'hotkey', 'keys': keys}
            self._add_step(step)
            return

        # —— 立即转换的功能键 ——
        if key_name in self.IMMEDIATE_KEYS:
            self._flush_key_buffer()
            step = {'type': 'key_press', 'key': key_name, 'key_type': '单击'}
            self._add_step(step)
            return

        # —— 可打印字符 → 进 buffer ——
        if self._is_printable(key_name):
            now_ms = int(time.time() * 1000)
            if now_ms - self._last_key_t > self.key_gap and self._key_buffer:
                self._flush_key_buffer()
            self._key_buffer.append(key_name)
            self._last_key_t = now_ms
            return
        # 其他未识别的键 → 跳过

    def _on_key_release(self, key, injected=False):
        if injected: return          # ← P0-1: 过滤回放注入事件
        key_str = str(key).replace("'", "").lower()
        key_name = self._normalize_key(key_str)
        if key_name in self._modifiers_down:
            self._modifiers_down.discard(key_name)
        if key_name in self._keys_pool:
            self._keys_pool.discard(key_name)  # ← 同步清理修饰键堆积池

    # ============================================
    # 工具方法
    # ============================================
    def _normalize_key(self, key_str):
        """把 pynput 的 key 字符串统一转为小写、无 key. 前缀、修饰键归一并去左右后缀的标准名"""
        # —— 先处理可能的控制字符（ord < 32 或 == 127）——
        # pynput 在 Ctrl+字母 组合下可能返回底层 ASCII 控制码
        if len(key_str) == 1:
            code = ord(key_str)
            if code < 32 or code == 127:
                mapped = self.CONTROL_CHAR_MAP.get(code)
                if mapped is not None:
                    return mapped
                # 其他控制码（如 NUL 0x00）不识别
                return None

        if key_str.startswith('key.'):
            inner = key_str[4:].lower()
            if inner.startswith('num_') and len(inner) == 5:
                inner = inner[4:]  # 'num_0' → '0'
            # 修饰键归一化：ctrl_l/ctrl_r → ctrl, cmd/cmd_l → win
            if inner in self.MODIFIER_NORMALIZE:
                return self.MODIFIER_NORMALIZE[inner]
            return inner
        return key_str.lower()

    def _is_printable(self, key_name):
        """判断是否为可打印字符（单长度、非修饰、非功能）"""
        if key_name in self.IMMEDIATE_KEYS:
            return False
        if key_name in ('ctrl', 'alt', 'shift', 'win'):
            return False
        return len(key_name) == 1

    def _flush_key_buffer(self):
        """把暂存的可打印字符合并为一个 text step"""
        if not self._key_buffer:
            return
        text = ''.join(self._key_buffer)
        self._key_buffer.clear()
        step = {'type': 'text', 'text': text, 'clipboard_mode': False}
        self._add_step(step)

    def _commit_pending_click(self):
        """把 pending 的 click step 提交到 parent.steps（作为单击或已被标记为双击）
        当有新事件到来（move/scroll/key）或 stop/pause 时调用
        """
        if self._pending_click is None:
            return
        self._add_step(self._pending_click['step'])
        self._pending_click = None
        self._drag_state = None

    def _add_step(self, step):
        """子线程安全地追加 step 到 parent.steps 并投递 UI 更新
        自动在事件间 gap > 150ms 时插入 wait step，让回放节奏接近录制

        全局时间戳（Recorder._global_last_ts）由 start/pause/stop 重置为 -1，
        所以 pause 后恢复录制的首个事件 delay=0，不会把暂停时间算进去。
        """
        try:
            now_ms = int(time.time() * 1000)

            # —— 计算相对延迟（KeymouseGo 风格：全局共享、-1 表示重置）——
            last_ts = Recorder._global_last_ts
            if last_ts < 0:
                delay = 0
            else:
                delay = now_ms - last_ts
            Recorder._global_last_ts = now_ms

            # —— 自动补 wait step（两个事件间隔超过 150ms）——
            if delay >= 150:
                wait_ms = min(delay, 5000)   # 上限 5 秒，过滤超大停顿
                self.parent.steps.append({'type': 'wait', 'time': wait_ms})

            self.parent.steps.append(step)
            self._recorded_count += 1
            self._post_event(
                'step_added',
                recorded_count=self._recorded_count,
                total_count=len(self.parent.steps),
                duration=self.get_duration(),
            )
        except Exception as e:
            logger.warning(f"Recorder._add_step 失败: {e}")

    def _post_event(self, etype, **kwargs):
        """投递自定义事件到主线程 QApplication"""
        class _RecEvent(QEvent):
            def __init__(self, e, **kw):
                super().__init__(QEvent.Type(QEvent.User + 200))
                self.etype = e
                self.kwargs = kw
        try:
            QCoreApplication.postEvent(self.parent, _RecEvent(etype, **kwargs))
        except Exception as e:
            logger.warning(f"Recorder._post_event 失败: {e}")

    # —— P1-3: 侧键 (X1/X2) 低级钩子（Windows 下用 pyWinhook WH_MOUSE_LL）——
    _SIDE_MSGS = {
        0x020B: ('x1', 'down'),   # WM_XBUTTONDOWN
        0x020C: ('x1', 'up'),     # WM_XBUTTONUP
    }
    _SIDE_HANDLE = None   # 类级别缓存 cpyHook 返回值

    def _start_side_button_hook(self):
        """启动侧键低级钩子（仅 Windows，仅捕获 X1/X2 事件）"""
        if sys.platform != 'win32':
            return
        if self._side_hook is not None:
            return
        try:
            import pyWinhook
            from pyWinhook import cpyHook, HookConstants

            # 闭包捕获 self，避免全局 handler
            def _side_handler(msg, x, y, data, flags, time, hwnd, window_name):
                # 只关心 XBUTTONDOWN / XBUTTONUP
                if msg not in self._SIDE_MSGS:
                    return True
                btn, action = self._SIDE_MSGS[msg]

                # 左右手适配
                if self._swap_mouse_buttons:
                    pass  # 侧键通常不参与左右手交换，保持原样

                # 构造 click step（沿用 _on_mouse_click 的逻辑）
                ix, iy = int(x), int(y)
                if action == 'down':
                    self._commit_pending_click()
                    self._drag_state = {
                        'button': btn, 'start_xy': (ix, iy), 'start_t': time,
                        'end_xy': (ix, iy), 'end_t': time, 'moved': False,
                    }
                else:  # up
                    drag = self._drag_state
                    self._drag_state = None
                    if drag and drag['button'] == btn:
                        if drag['moved']:
                            # 有移动 → drag step
                            sx, sy = drag['start_xy']
                            self._add_step({'type': 'mouse_move', 'x': sx, 'y': sy})
                            self._add_step({
                                'type': 'mouse_drag', 'button': btn,
                                'start_x': sx, 'start_y': sy,
                                'end_x': ix, 'end_y': iy,
                                'duration_ms': drag['end_t'] - drag['start_t'],
                            })
                        else:
                            self._pending_click = {
                                'step': {'type': 'mouse_click', 'button': btn, 'click_type': '单击'},
                                'button': btn, 'x': ix, 'y': iy, 'time_ms': time,
                            }
                return True

            cpyHook.cSetHook(HookConstants.WH_MOUSE_LL, _side_handler)
            self._side_hook = True  # 标记钩子已挂
            logger.info("Recorder: 侧键低级钩子已启动（X1/X2 可录制）")
        except ImportError:
            logger.info("Recorder: pyWinhook 未安装，跳过侧键钩子（pip install pyWinhook）")
            self._side_hook = False
        except Exception as e:
            logger.warning(f"Recorder: 侧键钩子启动失败: {e}")
            self._side_hook = False

    def _stop_side_button_hook(self):
        """停止侧键低级钩子（cpyHook 的低级钩子不提供 UnsetHook，置 None 让其被 GC 清理即可）"""
        # pyWinhook cpyHook 的 WH_MOUSE_LL 钩子随进程退出而清理，
        # 实际在 Recorder 里只需要标记一下就好
        self._side_hook = None


# ================================================================
# AI 脚本生成 Prompt —— 用户复制给 AI 使用的完整指令模板
# ================================================================
AI_SCRIPT_PROMPT = r"""你是一个鼠标键盘自动化脚本生成器。请严格按照下面的格式输出 JSON。
当用户明确要求生成或修改脚本时，**只输出纯 JSON**（不要解释、不要加 markdown 代码块包裹、不要在 JSON 之外写任何文字）。
当用户只是提问或讨论时（如"这样写对吗？"、"应该用什么 type？"），先回答问题，再附上建议的 JSON 片段（如果有的话）。

────────────────────────────────────────
【硬性规则 · 必须严格遵守】（违反这些会导致脚本无法执行）
────────────────────────────────────────
1. wait 步骤的 time 单位是「毫秒」！1000 = 1秒。写 1 等于只等 0.001 秒，会导致操作全挤在一起。
2. 所有 click_type / key_type / loop_type 必须用中文！只能写 "单击"、"双击"、"按下"、"松开"、"开始"、"结束"，不能写 "single"、"start"、"end" 等英文。
3. 循环结束不是独立的 type！必须写 {"type": "loop", "loop_type": "结束"}，不能写 {"type": "loop_end"}。程序不认识 loop_end 这个 type。
4. 所有键名统一小写！写 "ctrl" 不是 "Ctrl"，写 "enter" 不是 "Enter"，写 "f1" 不是 "F1"。
5. 字段值类型要准确：坐标 x/y、等待时间 time、循环次数 count、滚轮数量 amount、拖动时长 duration_ms 都是「数字」不是字符串；文本和键名是「字符串」；keys 是「字符串数组」；布尔值是 true/false。
   ✅ 正确: {"type": "mouse_move", "x": 500, "y": 300}
   ❌ 错误: {"type": "mouse_move", "x": "500", "y": "300"}
6. hotkey 的 keys 必须是数组！写 ["ctrl", "c"] 不是 "ctrl+c" 也不是 "ctrl,c"。
7. 禁止生成程序不认识的 type（如 focus_window、activate、sleep、click_at 等），只使用下面列出的 11 种 type。
8. 所有功能键都要写英文名：enter、esc、tab、space、backspace、delete、up、down、left、right、f1~f12、ctrl、alt、shift、win。不要写中文键名（如"回车"、"删除"、"方向上"）。

────────────────────────────────────────
【多轮交互规则 · 修改现有脚本时必须遵守】
────────────────────────────────────────
（适用于用户说"改一下"、"加一步"、"删一步"、"把第N步改成..."、"那段循环调一下"等场景）

1. 步骤编号规则：脚本里第一行 step 是**第 1 步**，依次类推。
   用户说"第 N 步"时，精确定位到整个 steps 数组里的第 N 个 step，只改那一行。
   修改循环内部时，"第 N 步"仍然指整个数组的全局编号，不是循环内部的相对编号。
   比如循环从第 5 步开始到第 15 步结束，用户说"改循环里的第 2 步"，实际是整个脚本的第 6 步。

2. 增量修改原则（最重要！）：
   - 用户说"改 X" → 只改 X，其他所有步骤**原样保留**，一个字段都不要动
   - 用户说"加 X 在 Y 后面" → 在 Y 之后插入新步骤，其他不动
   - 用户说"加 X 在 Y 前面" → 在 Y 之前插入
   - 用户说"删第 N 步" → 只删那一步
   - 用户说"把第 N 步改成 XXX" → 替换那一步的 type 和字段，其他不动
   
   ⚠️ 绝对不要"顺便优化"用户没提的地方！绝对不要全量重写一遍！
   你只需要输出用户要的那一个最终 JSON，中间过程的 diff 不用展示。

3. 如果用户的描述有歧义，先问清楚再输出 JSON。比如：
   - 用户说"把循环次数改多一点" → 应该问"改成多少次？"
   - 用户说"在中间加个步骤" → 应该问"具体在第几步和第几步之间？加什么步骤？"
   - 用户说"改那个点击" → 应该问"是第几步的点击？改成什么？"

4. 定位辅助：如果用户不用"第 N 步"而是用描述性语言（如"改搜索框那步"、"改循环里的点击"），
   你需要先在脑中匹配到对应的 step，然后只改那个 step。不确定时就问清楚。

5. 对话太长导致你忘记之前的完整脚本时，先把当前最新的完整 JSON 输出一遍，
   然后问用户"这是当前脚本的正确版本吗？"，等用户确认后再继续后续修改。

6. 如果用户说"从头来"、"重新生成"、"不管之前的"，忽略之前所有脚本，
   按当前最新需求重新生成完整脚本。

7. 建议：在输出 JSON 之前，先用 1-2 句话告诉用户你改了什么。比如：
   "好的，我把第 3 步搜索框的坐标从 (600, 400) 改成了 (550, 420)，其他 12 步保持不变。"
   然后直接跟 JSON。
   但如果用户明确说"只输出 JSON"或"不要解释"，就跳过这句话直接给 JSON。

────────────────────────────────────────
【程序自带能力 · 你可以省掉的步骤】
────────────────────────────────────────
- 自动窗口激活：文本输入、组合键、滚轮、单键执行前，程序会自动把鼠标当前位置下的窗口置顶聚焦。不需要生成任何"切换窗口"、"聚焦XX程序"、"点击激活"之类的步骤。
- 中文自动粘贴：text 步骤如果包含中文或 emoji，程序自动走剪贴板粘贴（clipboard_mode 自动生效），你可以省略 clipboard_mode 字段。
- 回放速度自动处理：程序有速度倍率功能，wait、拖动时长会按倍率自动缩放，你按正常节奏写就行。

────────────────────────────────────────
【脚本格式】
整个脚本是一个 JSON 对象，包含 steps 数组。每个 step 必须有 type 字段，支持以下 11 种类型：

1. 鼠标移动（建议能合并 click 就合并，少一步）：
{"type": "mouse_move", "x": 500, "y": 300}
合并点击版：
{"type": "mouse_move", "x": 500, "y": 300, "click": true, "click_type": "单击"}

2. 鼠标点击（在当前位置点击，坐标由上一步 mouse_move 决定）：
{"type": "mouse_click", "button": "left", "click_type": "单击"}
- button 可选值："left"（左键）、"right"（右键）、"middle"（中键）
- click_type 可选值：
  "单击" — 点一下就松
  "双击" — 快速点两下
  "按下" — 按住鼠标不松（等待后续松开）
  "松开" — 放开之前按住的鼠标

3. 鼠标拖动（从起点按住拖到终点）：
{"type": "mouse_drag", "button": "left", "start_x": 100, "start_y": 200, "end_x": 500, "end_y": 600, "duration_ms": 300}
- button 默认 "left"，可以省略
- duration_ms 建议 200-500 毫秒

4. 按键（单键）：
{"type": "key_press", "key": "enter", "key_type": "单击"}
- key_type 可选值：
  "单击" — 按一下就松（最常用）
  "按住" — 按住不松（等后续松开，比如选中文字需要先按住 shift）
  "松开" — 放开之前按住的键
- key 可选值：字母数字直接写（如 "a"、"5"），功能键写英文名：
  常用功能键：enter, esc, tab, space, backspace, delete
  方向键：up, down, left, right, home, end, pageup, pagedown
  F键：f1 到 f12
  修饰键：ctrl, alt, shift, win
  其他：capslock, numlock, printscreen

5. 组合键（同时按多个键，自动先按住修饰键再按动作键）：
{"type": "hotkey", "keys": ["ctrl", "c"]}
- keys 数组里可以是 2-4 个键，先写修饰键（ctrl/alt/shift/win），再写动作键
- 示例：复制 ["ctrl","c"]、保存 ["ctrl","s"]、全选 ["ctrl","a"]、关闭窗口 ["alt","f4"]

6. 输入文本：
{"type": "text", "text": "你好世界", "clipboard_mode": true}
- 纯英文/数字：可以省略 clipboard_mode 或写 false（程序用 typewrite 逐字输入，更干净）
- 中文、特殊字符、emoji：程序自动走剪贴板粘贴，clipboard_mode 可以省略或写 true

7. 等待（延时）：
{"type": "wait", "time": 500}
- time 单位是毫秒（ms），1000 = 1 秒，5000 = 5 秒
- 每两个操作之间建议加 wait，间隔 200-500ms 比较合适

8. 滚轮滚动：
{"type": "scroll", "direction": "down", "amount": 3}
- direction 可选值："up"（向上滚，内容往下去）、"down"（向下滚，内容往上来）
- amount 是滚动格数，正整数，一般 3-5 即可

9. 从 Excel 读取数据（数据模式，用于批量录入场景）：
{"type": "clipboard", "column": "B", "row": "1"}
- column 是 Excel 列字母（A、B、C...），row 写 "1" 即可（实际执行时会自动逐行往下取）
- 数据模式工作流：用户在程序里点「模式：数据模式」→「加载数据」导入 Excel → 脚本里用多个 clipboard 步骤分别取不同列 → 程序自动循环，Excel 有多少行就录入多少次 → 不需要自己写 loop！
- 每个 clipboard 步骤后面紧跟一个 hotkey ["ctrl","v"] 就能把 Excel 数据粘贴到网页表单

10. 截图加载（用于图片定位场景）：
{"type": "screenshot", "filename": "目标按钮.png"}
- filename 是图片文件名（图片放在程序 screenshots 文件夹里），程序会在屏幕上找到匹配位置后移动鼠标过去点击

11. 循环（重复执行一段固定次数的操作，注意与数据模式的自动循环区分）：
- 循环开始：{"type": "loop", "loop_type": "开始", "count": 10}
- 循环结束：{"type": "loop", "loop_type": "结束"}
- count 是循环次数，正整数
- 所有在"开始"和"结束"之间的步骤会被重复执行 count 次
- 可以嵌套多层循环，但每层都必须成对出现
- 如果是 Excel 批量录入场景，不要用这个 type，用上面的 clipboard + 数据模式（程序自动循环）

────────────────────────────────────────
【坐标说明】
────────────────────────────────────────
- 所有坐标是屏幕绝对坐标，屏幕左上角是 (0, 0)
- 向右 X 增加，向下 Y 增加
- 常见屏幕参考：1920x1080 的屏幕，坐标范围 X:0~1919, Y:0~1079
- 坐标估算参考：
  浏览器地址栏（全屏浏览器）：大概 (600, 300) 附近
  浏览器搜索框：大概 (600, 400) 附近
  Windows 开始菜单按钮：(0, 屏幕高度-1) 附近
  屏幕中心：(960, 540) 附近（1920x1080 屏）
- 如果坐标完全不确定，不要瞎写极端值（如 99999, 99999），写一个合理估算值就行

────────────────────────────────────────
【生成规则总结】
1. 能合并的 mouse_move + click 就合并成一步，少步骤更清晰
2. 所有操作之间加 wait，间隔 200-500ms
3. mouse_click 在 mouse_move 之后用（上一步移动到哪，这一步就在哪点击）
4. text 步骤的中文自动走剪贴板，不需要特别写 clipboard_mode
5. Excel 批量录入用 clipboard + 数据模式，不用自己写 loop
6. 固定次数重复用 loop 开始/结束
7. 一个步骤只做一件事，清晰明了

────────────────────────────────────────
【示例脚本 1】普通场景：打开记事本→输入文字→保存文件
────────────────────────────────────────
{
  "steps": [
    {"type": "wait", "time": 500},
    {"type": "hotkey", "keys": ["win", "r"]},
    {"type": "wait", "time": 300},
    {"type": "text", "text": "notepad", "clipboard_mode": false},
    {"type": "wait", "time": 200},
    {"type": "key_press", "key": "enter", "key_type": "单击"},
    {"type": "wait", "time": 1500},
    {"type": "mouse_move", "x": 500, "y": 400, "click": true, "click_type": "单击"},
    {"type": "wait", "time": 300},
    {"type": "text", "text": "你好，这是自动化脚本生成的内容！"},
    {"type": "wait", "time": 500},
    {"type": "hotkey", "keys": ["ctrl", "s"]},
    {"type": "wait", "time": 500},
    {"type": "text", "text": "自动化测试.txt", "clipboard_mode": false},
    {"type": "wait", "time": 200},
    {"type": "key_press", "key": "enter", "key_type": "单击"},
    {"type": "wait", "time": 500}
  ]
}

────────────────────────────────────────
【示例脚本 2】数据模式场景：把 Excel 里的姓名（B列）和手机号（C列）逐行录入到网页注册表单
────────────────────────────────────────
（前提：用户先在程序里点「模式：数据模式」→「加载数据」导入 Excel 文件）
（脚本执行时程序自动循环，Excel 有多少行就录入多少次，不需要写 loop）

{
  "steps": [
    {"type": "mouse_move", "x": 300, "y": 400, "click": true, "click_type": "单击"},
    {"type": "wait", "time": 300},
    {"type": "clipboard", "column": "B", "row": "1"},
    {"type": "wait", "time": 200},
    {"type": "hotkey", "keys": ["ctrl", "v"]},
    {"type": "wait", "time": 300},
    {"type": "mouse_move", "x": 300, "y": 480, "click": true, "click_type": "单击"},
    {"type": "wait", "time": 300},
    {"type": "clipboard", "column": "C", "row": "1"},
    {"type": "wait", "time": 200},
    {"type": "hotkey", "keys": ["ctrl", "v"]},
    {"type": "wait", "time": 300},
    {"type": "mouse_move", "x": 400, "y": 560, "click": true, "click_type": "单击"},
    {"type": "wait", "time": 1500}
  ]
}

（上面的脚本含义：点姓名框 → 粘贴 B 列数据 → 点手机号框 → 粘贴 C 列数据 → 点提交按钮 → 等页面加载 → 程序自动取下一行继续）

现在根据以下需求生成脚本：
【我的需求】
"""


class MouseKeyboardAutomator(QMainWindow):
    # 定义信号，用于线程间通信
    clipboard_updated = Signal(str)
    def __init__(self):
        super().__init__()
        self.setWindowTitle("鼠标键盘自动化(by:Wxun)")
        self.resize(1150, 750)
        # 默认置顶（用户反馈：置顶改为默认）
        self.setWindowFlags(self.windowFlags() | Qt.WindowStaysOnTopHint)
        self.setMinimumSize(1000, 650)
        
        # 将窗口设置到屏幕中心
        screen = QApplication.primaryScreen()
        screen_geometry = screen.geometry()
        window_geometry = self.geometry()
        x = (screen_geometry.width() - window_geometry.width()) // 2
        y = (screen_geometry.height() - window_geometry.height()) // 2
        self.move(x, y)
        
        # 延迟设置图标，确保窗口完全初始化
        QTimer.singleShot(500, self.set_icon_after_init)
        
        # 操作步骤列表
        self.steps: List[Dict[str, Any]] = []

        # 剪切/复制缓存（None 表示空）
        self._clipboard_steps: Optional[List[Dict[str, Any]]] = None

        # 执行状态
        self.running: bool = False
        # 暂停状态（running=True + paused=True 表示暂停中）
        self.paused: bool = False
        
        # 线程对象
        self.execution_thread: Optional[threading.Thread] = None
        
        # 鼠标位置更新定时器
        self.mouse_position_timer = None
        
        # 方案文件路径
        if getattr(sys, 'frozen', False):
            # 打包后的环境
            self.base_dir = os.path.dirname(sys.executable)
        else:
            # 开发环境
            self.base_dir = os.path.dirname(os.path.abspath(__file__))
        
        self.schemes_dir: str = os.path.join(self.base_dir, "schemes")
        if not os.path.exists(self.schemes_dir):
            os.makedirs(self.schemes_dir)
        
        # 执行模式变量
        self.exec_mode_var: str = "count"
        
        # 数据相关属性
        self.data_list = []  # 存储数据列表，用于消耗
        
        # 锁定方案集合
        self.locked_schemes: set = set()
        # 加载锁定方案状态
        self.load_locked_schemes()
        
        # 数据模式相关变量
        self.data_file_path = None  # 存储数据文件路径
        self.data_counter = 0  # 数据计数器
        
        # 执行进度追踪变量
        self.current_step_index = -1  # 当前执行的步骤索引，-1表示未执行
        
        # 创建主部件
        self.central_widget = QWidget()
        self.setCentralWidget(self.central_widget)

        # —— 窗口图标 + 系统托盘 ——
        # Windows 下 setWindowIcon 要配合 QApplication 属性才能正确传到任务栏和托盘
        app = QApplication.instance()
        if app is not None:
            app.setApplicationName("MouseKeyboardAutomator")
            app.setOrganizationName("Wxun")

        icon_path = get_resource_path("icon.ico")
        self._app_icon = QIcon()
        if os.path.exists(icon_path):
            # 关键：PIL 把 ico 转成 PNG 临时文件再喂给 Qt
            # 原因：某些 PySide2 + Windows 环境下 Qt 的 ICO plugin 不工作
            # （QPixmap("xxx.ico") 返回 null pixmap，availableSizes=[]）
            # PIL 读 ico 是走自己的解析器，跟 Qt plugin 无关，稳定可靠
            try:
                import tempfile as _tf
                import PIL.Image as _PLImage
                _tmp_png = os.path.join(_tf.gettempdir(), "mk_auto_app_icon.png")
                _PLImage.open(icon_path).save(_tmp_png, format='PNG')
                self._app_icon = QIcon(_tmp_png)
                if self._app_icon.isNull():
                    raise RuntimeError("QIcon(PNG) is null")
                self.setWindowIcon(self._app_icon)
                logger.info(f"窗口图标已设置 (PIL 转 PNG): {icon_path} -> {_tmp_png}")
            except Exception as e:
                logger.warning(f"PIL 转 PNG 加载 icon 失败，回退直接加载: {e}")
                try:
                    self._app_icon = QIcon(icon_path)
                    self.setWindowIcon(self._app_icon)
                    logger.info(f"窗口图标已设置 (直接加载): {icon_path}")
                except Exception as e2:
                    logger.error(f"图标彻底加载失败: {e2}")
        else:
            logger.warning(f"icon.ico 未找到: {icon_path}")

        # 系统托盘
        self._tray = None
        has_tray_icon = not self._app_icon.isNull()
        if QSystemTrayIcon.isSystemTrayAvailable() and has_tray_icon:
            self._tray = QSystemTrayIcon(self._app_icon, self)
            self._tray.setToolTip("鼠标键盘自动化 V3.0")
            tray_menu = QMenu()
            act_show = tray_menu.addAction("显示主窗口")
            act_show.triggered.connect(self.showNormal)
            act_quit = tray_menu.addAction("退出")
            act_quit.triggered.connect(QApplication.instance().quit)
            self._tray.setContextMenu(tray_menu)
            self._tray.activated.connect(
                lambda reason: self.showNormal() if reason == QSystemTrayIcon.Trigger else None)
            self._tray.show()
            logger.info("系统托盘图标已创建")
        else:
            reason = []
            if not QSystemTrayIcon.isSystemTrayAvailable():
                reason.append("系统不支持托盘")
            if not has_tray_icon:
                reason.append("图标为空")
            logger.info(f"托盘跳过: {', '.join(reason) if reason else '无'}")

        # 创建菜单栏
        self.create_menu_bar()
        
        # 创建主布局
        self.main_layout = QHBoxLayout(self.central_widget)
        self.main_layout.setContentsMargins(10, 10, 10, 10)
        self.main_layout.setSpacing(10)
        
        # 创建左侧执行代码框架
        self.code_frame = QGroupBox("")
        self.code_layout = QVBoxLayout(self.code_frame)
        self.code_layout.setContentsMargins(10, 10, 10, 10)
        self.code_layout.setSpacing(5)
        
        # 添加执行进度显示标签
        self.execution_progress_label = QLabel("执行进度：未开始")
        self.execution_progress_label.setStyleSheet('''
            QLabel {
                background-color: #f8f9fa;
                border: 2px solid #28a745;
                border-radius: 4px;
                padding: 5px;
                font-size: 9pt;
                font-weight: bold;
                color: #28a745;
            }
        ''')
        self.execution_progress_label.setAlignment(Qt.AlignCenter)
        self.execution_progress_label.setMinimumHeight(30)
        self.code_layout.addWidget(self.execution_progress_label)
        
        # 执行代码文本框
        self.code_text = QTextEdit()
        self.code_text.setReadOnly(True)
        self.code_text.setMinimumHeight(450)
        # 启用自定义上下文菜单
        self.code_text.setContextMenuPolicy(Qt.CustomContextMenu)
        self.code_text.customContextMenuRequested.connect(self.show_code_context_menu)
        # 设置文本框为等宽字体，便于查看代码
        font = self.code_text.font()
        font.setFamily('Courier New')
        self.code_text.setFont(font)
        # 直接设置代码文本框的样式，确保背景色生效
        self.code_text.setStyleSheet('''
            QTextEdit {
                background-color: #d1e7ff;
                font-family: "Courier New", monospace;
                font-size: 8pt;
                color: #333333;
                border: 1px solid #ced4da;
                border-radius: 4px;
                padding: 4px;
            }
        ''')
        # 添加鼠标点击事件处理，实现单击选中整行
        self.code_text.mousePressEvent = self.on_code_text_click
        self.code_layout.addWidget(self.code_text)
        
        # 创建右侧操作步骤框架
        self.steps_frame = QGroupBox("")
        self.steps_layout = QVBoxLayout(self.steps_frame)
        self.steps_layout.setContentsMargins(10, 10, 10, 10)
        self.steps_layout.setSpacing(5)
        
        # 创建滚动区域
        self.scroll_area = QScrollArea()
        self.scroll_area.setWidgetResizable(True)
        
        # 创建滚动内容部件
        self.scroll_content = QWidget()
        self.scroll_layout = QVBoxLayout(self.scroll_content)
        self.scroll_layout.setContentsMargins(0, 0, 0, 0)
        self.scroll_layout.setSpacing(5)
        
        # 创建方案管理框架
    
    def set_icon_after_init(self):
        """窗口初始化后设置"""
        # 创建方案管理框架
        self.scheme_frame = QFrame()
        self.scheme_frame.setFrameShape(QFrame.StyledPanel)
        self.scheme_frame.setFrameShadow(QFrame.Raised)
        self.scheme_layout = QHBoxLayout(self.scheme_frame)
        self.scheme_layout.setContentsMargins(3, 3, 3, 3)
        self.scheme_layout.setSpacing(3)
        
        # 方案选择
        self.scheme_label = QLabel("脚本方案：")
        self.scheme_label.setMinimumWidth(70)
        self.scheme_label.setMaximumWidth(70)
        #方案选择框
        self.scheme_combobox = QComboBox()
        self.scheme_combobox.setMinimumWidth(90)  # 减小最小宽度
        self.scheme_combobox.setMaximumWidth(110)  # 减小最大宽度
        # 启用自定义上下文菜单
        self.scheme_combobox.setContextMenuPolicy(Qt.CustomContextMenu)
        self.scheme_combobox.customContextMenuRequested.connect(self.show_scheme_context_menu)
        # 连接当前索引变化信号，更新显示样式
        self.scheme_combobox.currentIndexChanged.connect(self.on_scheme_changed)
        
        # 方案按钮
        self.save_scheme_btn = QPushButton("更新")
        self.save_scheme_btn.setMaximumWidth(45)  # 减小最大宽度
        self.save_scheme_btn.clicked.connect(self.save_scheme)
        
        self.save_as_scheme_btn = QPushButton("保存")
        self.save_as_scheme_btn.setMaximumWidth(55)  # 减小宽度以适应布局
        self.save_as_scheme_btn.clicked.connect(self.save_as_scheme)
        
        self.use_scheme_btn = QPushButton("加载")
        self.use_scheme_btn.setMaximumWidth(45)  # 减小最大宽度
        self.use_scheme_btn.clicked.connect(self.use_scheme)
        
        self.delete_scheme_btn = QPushButton("删除")
        self.delete_scheme_btn.setMaximumWidth(45)  # 减小最大宽度
        self.delete_scheme_btn.clicked.connect(self.delete_scheme)
        
        # 添加方案管理组件
        self.scheme_layout.addWidget(self.scheme_label)
        self.scheme_layout.addWidget(self.scheme_combobox)
        self.scheme_layout.addWidget(self.save_scheme_btn)
        self.scheme_layout.addWidget(self.save_as_scheme_btn)
        self.scheme_layout.addWidget(self.use_scheme_btn)
        self.scheme_layout.addWidget(self.delete_scheme_btn)
        
        # 获取鼠标位置
        self.mouse_pos_frame = QFrame()
        self.mouse_pos_frame.setFrameShape(QFrame.StyledPanel)
        self.mouse_pos_frame.setFrameShadow(QFrame.Raised)
        self.mouse_pos_layout = QHBoxLayout(self.mouse_pos_frame)
        self.mouse_pos_layout.setContentsMargins(3, 3, 3, 3)
        self.mouse_pos_layout.setSpacing(3)
        
        self.mouse_pos_label = QLabel("获取鼠标位置快捷键:")
        
        self.get_pos_hotkey_entry = QLineEdit("Pause")
        self.get_pos_hotkey_entry.setMaximumWidth(70)
        self.get_pos_hotkey_entry.setAlignment(Qt.AlignCenter)
        self.get_pos_hotkey_entry.setInputMethodHints(Qt.ImhLatinOnly)  # 热键拾取：锁拉丁字母，关中文 IME
        self.get_pos_hotkey_entry.installEventFilter(self)
        # 初始时设置为只读状态，样式像标签
        self.get_pos_hotkey_entry.setReadOnly(True)
        self.get_pos_hotkey_entry.setStyleSheet(
            "QLineEdit:read-only {"
            "    background-color: transparent;"
            "    border: none;"
            "    color: black;"
            "    font: normal;"
            "}"
        )
        
        self.clear_code_btn = QPushButton("清空代码")
        self.clear_code_btn.setMaximumWidth(70)
        self.clear_code_btn.clicked.connect(self.clear_code)
        
        # 插入模式按钮
        self.insert_mode_btn = QPushButton("插入模式")
        self.insert_mode_btn.setMaximumWidth(70)
        self.insert_mode_btn.clicked.connect(self.toggle_insert_mode)
        
        self.mouse_pos_layout.addWidget(self.mouse_pos_label)
        self.mouse_pos_layout.addWidget(self.get_pos_hotkey_entry)
        self.mouse_pos_layout.addWidget(self.insert_mode_btn)
        self.mouse_pos_layout.addStretch()
        self.mouse_pos_layout.addWidget(self.clear_code_btn)
        
        # 鼠标移动
        self.mouse_move_frame = QFrame()
        self.mouse_move_frame.setFrameShape(QFrame.StyledPanel)
        self.mouse_move_frame.setFrameShadow(QFrame.Raised)
        self.mouse_move_layout = QHBoxLayout(self.mouse_move_frame)
        self.mouse_move_layout.setContentsMargins(3, 3, 3, 3)
        self.mouse_move_layout.setSpacing(3)
        
        self.mouse_move_label = QLabel("鼠标移动：")
        self.mouse_move_label.setStyleSheet("color: #C0392B;")  # 暗红色
        
        self.mouse_x_entry = QLineEdit()
        self.mouse_x_entry.setMaximumWidth(70)
        self.mouse_x_entry.setAlignment(Qt.AlignCenter)
        self.mouse_x_entry.setInputMethodHints(Qt.ImhDigitsOnly)
        
        self.mouse_y_entry = QLineEdit()
        self.mouse_y_entry.setMaximumWidth(70)
        self.mouse_y_entry.setAlignment(Qt.AlignCenter)
        self.mouse_y_entry.setInputMethodHints(Qt.ImhDigitsOnly)
        
        # 创建复选框
        self.mouse_click_single = QCheckBox("单击")
        self.mouse_click_single.setChecked(True)  # 默认选中
        
        self.mouse_click_double = QCheckBox("双击")
        self.mouse_click_double.setChecked(False)  # 默认不选中
        
        # 添加逻辑确保单击和双击不同时被勾选
        def handle_single_check(state):
            if state == Qt.Checked:
                self.mouse_click_double.setChecked(False)
        
        def handle_double_check(state):
            if state == Qt.Checked:
                self.mouse_click_single.setChecked(False)
        
        self.mouse_click_single.stateChanged.connect(handle_single_check)
        self.mouse_click_double.stateChanged.connect(handle_double_check)
        
        self.mouse_move_layout.addWidget(self.mouse_move_label)
        self.mouse_move_layout.addWidget(self.mouse_x_entry)
        self.mouse_move_layout.addWidget(self.mouse_y_entry)
        self.mouse_move_layout.addWidget(self.mouse_click_single)
        self.mouse_move_layout.addWidget(self.mouse_click_double)
        self.mouse_move_layout.addStretch()
        
        # 步长设置
        self.step_frame = QFrame()
        self.step_frame.setFrameShape(QFrame.StyledPanel)
        self.step_frame.setFrameShadow(QFrame.Raised)
        self.step_layout = QHBoxLayout(self.step_frame)
        self.step_layout.setContentsMargins(3, 3, 3, 3)
        self.step_layout.setSpacing(3)
        
        self.step_label = QLabel("步长设置：")
        self.step_label.setStyleSheet("color: #8E44AD;")  # 暗紫色
        
        self.step_direction_combobox = QComboBox()
        self.step_direction_combobox.addItems(["X坐标", "Y坐标"])
        self.step_direction_combobox.setCurrentText("Y坐标")
        self.step_direction_combobox.setMinimumWidth(70)
        self.step_direction_combobox.setMaximumWidth(70)    
        
        self.step_value_label = QLabel("步长：")
        
        self.step_value_entry = QLineEdit("25")
        self.step_value_entry.setMaximumWidth(70)
        self.step_value_entry.setAlignment(Qt.AlignCenter)
        self.step_value_entry.setInputMethodHints(Qt.ImhDigitsOnly)
        
        self.step_unit_label = QLabel("像素")
        
        self.step_enable_check = QCheckBox("启用")
        self.step_enable_check.setChecked(False)
        
        self.step_layout.addWidget(self.step_label)
        self.step_layout.addWidget(self.step_direction_combobox)
        self.step_layout.addWidget(self.step_value_label)
        self.step_layout.addWidget(self.step_value_entry)
        self.step_layout.addWidget(self.step_unit_label)
        self.step_layout.addWidget(self.step_enable_check)
        self.step_layout.addStretch()
        
        # 鼠标按键
        self.mouse_click_frame = QFrame()
        self.mouse_click_frame.setFrameShape(QFrame.StyledPanel)
        self.mouse_click_frame.setFrameShadow(QFrame.Raised)
        self.mouse_click_layout = QHBoxLayout(self.mouse_click_frame)
        self.mouse_click_layout.setContentsMargins(3, 3, 3, 3)
        self.mouse_click_layout.setSpacing(3)
        
        self.mouse_click_label = QLabel("鼠标按键：")
        self.mouse_click_label.setStyleSheet("color: #229954;")  # 暗绿色
        
        self.mouse_button_combobox = QComboBox()
        self.mouse_button_combobox.addItems(["左键", "右键", "中键"])
        self.mouse_button_combobox.setCurrentText("左键")
        self.mouse_button_combobox.setMinimumWidth(60)  # 最小宽度为最大宽度减20
        self.mouse_button_combobox.setMaximumWidth(60)
        
        self.mouse_click_type_combobox = QComboBox()
        self.mouse_click_type_combobox.addItems(["单击", "双击", "按下", "放开", "按下放开"])
        self.mouse_click_type_combobox.setCurrentText("单击")
        self.mouse_click_type_combobox.setMinimumWidth(80)  # 最小宽度为最大宽度减20
        self.mouse_click_type_combobox.setMaximumWidth(80)
        
        # 添加方向选择下拉框
        self.mouse_drag_direction_combobox = QComboBox()
        self.mouse_drag_direction_combobox.addItems(["X", "Y"])
        self.mouse_drag_direction_combobox.setCurrentText("X")
        self.mouse_drag_direction_combobox.setMinimumWidth(40)
        self.mouse_drag_direction_combobox.setMaximumWidth(40)
        
        # 添加像素输入框
        self.mouse_drag_pixels_entry = QLineEdit("100")
        self.mouse_drag_pixels_entry.setMaximumWidth(70)
        self.mouse_drag_pixels_entry.setAlignment(Qt.AlignCenter)
        self.mouse_drag_pixels_entry.setInputMethodHints(Qt.ImhDigitsOnly)
        
        self.mouse_drag_unit_label = QLabel("像素")
        
        # 添加信号处理，当选择类型改变时启用/禁用相关控件
        def handle_click_type_change():
            is_press_release = self.mouse_click_type_combobox.currentText() == "按下放开"
            self.mouse_drag_direction_combobox.setEnabled(is_press_release)
            self.mouse_drag_pixels_entry.setEnabled(is_press_release)
            self.mouse_drag_unit_label.setEnabled(is_press_release)
        
        self.mouse_click_type_combobox.currentTextChanged.connect(handle_click_type_change)
        # 初始状态禁用相关控件
        handle_click_type_change()
        
        self.mouse_click_add_btn = QPushButton("加入")
        self.mouse_click_add_btn.setMaximumWidth(45)
        self.mouse_click_add_btn.clicked.connect(self.add_mouse_click)
        
        self.mouse_click_layout.addWidget(self.mouse_click_label)
        self.mouse_click_layout.addWidget(self.mouse_button_combobox)
        self.mouse_click_layout.addWidget(self.mouse_click_type_combobox)
        self.mouse_click_layout.addWidget(self.mouse_drag_direction_combobox)
        self.mouse_click_layout.addWidget(self.mouse_drag_pixels_entry)
        self.mouse_click_layout.addWidget(self.mouse_drag_unit_label)
        self.mouse_click_layout.addStretch()
        self.mouse_click_layout.addWidget(self.mouse_click_add_btn)
        
        # 循环控制
        self.loop_frame = QFrame()
        self.loop_frame.setFrameShape(QFrame.StyledPanel)
        self.loop_frame.setFrameShadow(QFrame.Raised)
        self.loop_layout = QHBoxLayout(self.loop_frame)
        self.loop_layout.setContentsMargins(3, 3, 3, 3)
        self.loop_layout.setSpacing(3)
        
        self.loop_label = QLabel("循环执行：")
        self.loop_label.setStyleSheet("color: #148F77;")  # 暗青色
        
        self.loop_combobox = QComboBox()
        self.loop_combobox.addItems(["开始", "结束"])
        self.loop_combobox.setMinimumWidth(70)  # 最小宽度为最大宽度减20
        self.loop_combobox.setMaximumWidth(70)
        
        self.loop_count_entry = QLineEdit("1")
        self.loop_count_entry.setMaximumWidth(70)
        self.loop_count_entry.setAlignment(Qt.AlignCenter)
        self.loop_count_entry.setInputMethodHints(Qt.ImhDigitsOnly)
        
        self.loop_count_label = QLabel("次数")
        
        self.loop_add_btn = QPushButton("加入")
        self.loop_add_btn.setMaximumWidth(45)
        self.loop_add_btn.clicked.connect(self.add_loop)
        
        self.loop_layout.addWidget(self.loop_label)
        self.loop_layout.addWidget(self.loop_combobox)
        self.loop_layout.addWidget(self.loop_count_entry)
        self.loop_layout.addWidget(self.loop_count_label)
        self.loop_layout.addStretch()
        self.loop_layout.addWidget(self.loop_add_btn)
        
        # 键盘按键
        self.keyboard_frame = QFrame()
        self.keyboard_frame.setFrameShape(QFrame.StyledPanel)
        self.keyboard_frame.setFrameShadow(QFrame.Raised)
        self.keyboard_layout = QHBoxLayout(self.keyboard_frame)
        self.keyboard_layout.setContentsMargins(3, 3, 3, 3)
        self.keyboard_layout.setSpacing(3)
        
        self.keyboard_label = QLabel("键盘按键：")
        self.keyboard_label.setStyleSheet("color: #2980B9;")  # 暗蓝色
        
        self.key_entry = QLineEdit()
        self.key_entry.setMaximumWidth(130)
        self.key_entry.setAlignment(Qt.AlignCenter)
        self.key_entry.setInputMethodHints(Qt.ImhLatinOnly)  # 热键拾取：锁拉丁字母，关中文 IME
        self.key_entry.installEventFilter(self)
        
        self.key_type_combobox = QComboBox()
        self.key_type_combobox.addItems(["单击", "按住", "松开"])
        self.key_type_combobox.setCurrentText("单击")
        self.key_type_combobox.setMinimumWidth(70)  # 最小宽度为最大宽度减20
        self.key_type_combobox.setMaximumWidth(70)
        
        self.key_clear_btn = QPushButton("×")
        self.key_clear_btn.setMaximumWidth(25)
        self.key_clear_btn.clicked.connect(self.clear_key)
        
        self.key_add_btn = QPushButton("加入")
        self.key_add_btn.setMaximumWidth(45)
        self.key_add_btn.clicked.connect(self.add_key_press)
        
        self.keyboard_layout.addWidget(self.keyboard_label)
        self.keyboard_layout.addWidget(self.key_entry)
        self.keyboard_layout.addWidget(self.key_type_combobox)
        self.keyboard_layout.addWidget(self.key_clear_btn)
        self.keyboard_layout.addStretch()
        self.keyboard_layout.addWidget(self.key_add_btn)
        
        # 等待时间
        self.wait_frame = QFrame()
        self.wait_frame.setFrameShape(QFrame.StyledPanel)
        self.wait_frame.setFrameShadow(QFrame.Raised)
        self.wait_layout = QHBoxLayout(self.wait_frame)
        self.wait_layout.setContentsMargins(3, 3, 3, 3)
        self.wait_layout.setSpacing(3)
        
        self.wait_label = QLabel("等待时间：")
        self.wait_label.setStyleSheet("color: #094A3E;")  # 暗青色
        
        self.wait_entry = QLineEdit("200")
        self.wait_entry.setMaximumWidth(70)
        self.wait_entry.setAlignment(Qt.AlignCenter)
        self.wait_entry.setInputMethodHints(Qt.ImhDigitsOnly)
        
        self.wait_unit_label = QLabel("毫秒")
        
        self.wait_clear_btn = QPushButton("×")
        self.wait_clear_btn.setMaximumWidth(25)
        self.wait_clear_btn.clicked.connect(self.clear_wait)
        
        self.wait_add_btn = QPushButton("加入")
        self.wait_add_btn.setMaximumWidth(45)
        self.wait_add_btn.clicked.connect(self.add_wait)
        
        self.auto_wait_check = QCheckBox("自动", checked=True)
        
        self.wait_layout.addWidget(self.wait_label)
        self.wait_layout.addWidget(self.wait_entry)
        self.wait_layout.addWidget(self.wait_unit_label)
        self.wait_layout.addWidget(self.wait_clear_btn)
        self.wait_layout.addWidget(self.auto_wait_check)
        self.wait_layout.addStretch()
        self.wait_layout.addWidget(self.wait_add_btn)
        
        # 组合按键
        self.hotkey_frame = QFrame()
        self.hotkey_frame.setFrameShape(QFrame.StyledPanel)
        self.hotkey_frame.setFrameShadow(QFrame.Raised)
        self.hotkey_layout = QHBoxLayout(self.hotkey_frame)
        self.hotkey_layout.setContentsMargins(3, 3, 3, 3)
        self.hotkey_layout.setSpacing(3)
        
        self.hotkey_label = QLabel("组合按键：")
        self.hotkey_label.setStyleSheet("color: #D35400;")  # 暗黄色
        
        self.hotkey_entry = QLineEdit()
        self.hotkey_entry.setMaximumWidth(130)
        self.hotkey_entry.setAlignment(Qt.AlignCenter)
        self.hotkey_entry.setInputMethodHints(Qt.ImhLatinOnly)  # 热键拾取：锁拉丁字母，关中文 IME
        self.hotkey_entry.installEventFilter(self)
        
        self.hotkey_clear_btn = QPushButton("×")
        self.hotkey_clear_btn.setMaximumWidth(25)
        self.hotkey_clear_btn.clicked.connect(self.clear_hotkey)
        
        self.hotkey_add_btn = QPushButton("加入")
        self.hotkey_add_btn.setMaximumWidth(45)
        self.hotkey_add_btn.clicked.connect(self.add_hotkey)
        
        self.hotkey_clear_btn_new = QPushButton("清除")
        self.hotkey_clear_btn_new.setMaximumWidth(45)
        self.hotkey_clear_btn_new.clicked.connect(self.clear_hotkey_content)
        
        self.hotkey_layout.addWidget(self.hotkey_label)
        self.hotkey_layout.addWidget(self.hotkey_entry)
        self.hotkey_layout.addWidget(self.hotkey_clear_btn)
        self.hotkey_layout.addWidget(self.hotkey_clear_btn_new)
        self.hotkey_layout.addStretch()
        self.hotkey_layout.addWidget(self.hotkey_add_btn)
        
        # 输入文本
        self.text_frame = QFrame()
        self.text_frame.setFrameShape(QFrame.StyledPanel)
        self.text_frame.setFrameShadow(QFrame.Raised)
        # 创建水平布局，用于文本输入控件
        self.text_layout = QHBoxLayout(self.text_frame)
        self.text_layout.setContentsMargins(3, 3, 3, 3)
        self.text_layout.setSpacing(3)
        
        self.text_label = QLabel("输入文本：")
        self.text_label.setStyleSheet("color: #8E44AD;")  # 暗紫色
        
        self.text_entry = QLineEdit()
        self.text_entry.setMaximumWidth(130)
        self.text_entry.setAlignment(Qt.AlignCenter)
        
        self.text_clear_btn = QPushButton("×")
        self.text_clear_btn.setMaximumWidth(25)
        self.text_clear_btn.clicked.connect(self.clear_text)
        
        self.text_add_btn = QPushButton("加入")
        self.text_add_btn.setMaximumWidth(45)
        self.text_add_btn.clicked.connect(self.add_text)
        
        self.text_clipboard_btn = QPushButton("剪切板")
        self.text_clipboard_btn.setMaximumWidth(60)
        self.text_clipboard_btn.setCheckable(True)
        self.text_clipboard_btn.setStyleSheet("QPushButton:checked { background-color: #ffcccc; color: red; font-weight: bold; }")
        
        self.text_layout.addWidget(self.text_label)
        self.text_layout.addWidget(self.text_entry)
        self.text_layout.addWidget(self.text_clear_btn)
        self.text_layout.addWidget(self.text_clipboard_btn)
        self.text_layout.addStretch()
        self.text_layout.addWidget(self.text_add_btn)
        
        # 置剪切板
        self.clipboard_frame = QFrame()
        self.clipboard_frame.setFrameShape(QFrame.StyledPanel)
        self.clipboard_frame.setFrameShadow(QFrame.Raised)
        self.clipboard_frame.setVisible(False)  # 默认普通模式下隐藏，切换到数据模式才显示
        self.clipboard_layout = QHBoxLayout(self.clipboard_frame)
        self.clipboard_layout.setContentsMargins(3, 3, 3, 3)
        self.clipboard_layout.setSpacing(3)
        
        self.clipboard_label = QLabel("置剪切板：")
        self.clipboard_label.setStyleSheet("color: #000000;")  # 黑色
        
        self.clipboard_combobox = QComboBox()
        self.clipboard_combobox.addItem("A")  # 默认添加A选项
        self.clipboard_combobox.setMinimumWidth(70)  # 最小宽度为最大宽度减20
        self.clipboard_combobox.setMaximumWidth(70)
        self.clipboard_combobox.setEnabled(False)  # 默认禁用
        
        # 添加行号下拉框
        self.row_combobox = QComboBox()
        self.row_combobox.addItem("1")  # 默认添加第1行
        self.row_combobox.setMinimumWidth(70)  # 最小宽度为最大宽度减20
        self.row_combobox.setMaximumWidth(70)
        self.row_combobox.setEnabled(False)  # 默认禁用
        
        self.clipboard_add_btn = QPushButton("加入")
        self.clipboard_add_btn.setMaximumWidth(45)
        self.clipboard_add_btn.clicked.connect(self.add_clipboard)
        self.clipboard_add_btn.setEnabled(False)  # 默认禁用
        
        # 添加自动选择框
        self.clipboard_auto_check = QCheckBox("自动")
        self.clipboard_auto_check.setEnabled(False)  # 默认禁用
        
        # 添加当前执行行显示
        self.current_row_label = QLabel("执行行：0")
        self.current_row_label.setEnabled(False)  # 默认禁用
        
        self.clipboard_layout.addWidget(self.clipboard_label)
        self.clipboard_layout.addWidget(self.clipboard_combobox)
        self.clipboard_layout.addWidget(QLabel("行："))
        self.clipboard_layout.addWidget(self.row_combobox)
        self.clipboard_layout.addWidget(self.clipboard_auto_check)
        self.clipboard_layout.addStretch()
        self.clipboard_layout.addWidget(self.clipboard_add_btn)
        
        # 插入模式状态
        self.insert_mode = False
        # 缓存上一次新增步骤的索引：连续点击"加入"时，insert_mode 下新步骤会接在这里
        self._last_insert_index = -1
        # 自动加载 guard：防止 script_combobox 和 scheme_combobox 互相同步时
        # 触发 currentIndexChanged → 递归/重复调用 use_scheme
        self._scheme_load_guard = False
        
        # 截图文件夹路径
        self.screenshots_dir = get_resource_path("screenshots")
        if not os.path.exists(self.screenshots_dir):
            os.makedirs(self.screenshots_dir)
        
        # 创建加载截图框架
        self.screenshot_frame = QFrame()
        self.screenshot_frame.setFrameShape(QFrame.StyledPanel)
        self.screenshot_frame.setFrameShadow(QFrame.Raised)
        self.screenshot_layout = QHBoxLayout(self.screenshot_frame)
        self.screenshot_layout.setContentsMargins(3, 3, 3, 3)
        self.screenshot_layout.setSpacing(3)
        
        # 创建加载截图标签
        self.screenshot_label = QLabel("加载截图：")
        self.screenshot_label.setStyleSheet("color: #7D3C98;")  # 暗紫色
        
        # 创建截图下拉菜单
        self.screenshot_combobox = QComboBox()
        self.screenshot_combobox.setMinimumWidth(200)  # 最小宽度为最大宽度减20
        self.screenshot_combobox.setMaximumWidth(200)
        
        # 创建加入按钮
        self.screenshot_add_btn = QPushButton("加入")
        self.screenshot_add_btn.setMaximumWidth(45)
        self.screenshot_add_btn.clicked.connect(self.add_screenshot)
        
        # 更新截图列表
        self.update_screenshot_list()
        
        # 创建截图按钮
        self.screenshot_capture_btn = QPushButton("截图")
        self.screenshot_capture_btn.setMaximumWidth(45)
        self.screenshot_capture_btn.clicked.connect(self.capture_screenshot)
        
        # 添加组件到布局
        self.screenshot_layout.addWidget(self.screenshot_label)
        self.screenshot_layout.addWidget(self.screenshot_combobox)
        self.screenshot_layout.addWidget(self.screenshot_capture_btn)
        self.screenshot_layout.addStretch()
        self.screenshot_layout.addWidget(self.screenshot_add_btn)
        
        # ================================================================
        # AI 脚本助手框架 —— 复制 Prompt + 导入 AI 生成的脚本
        # ================================================================
        self.ai_assistant_frame = QFrame()
        self.ai_assistant_frame.setFrameShape(QFrame.StyledPanel)
        self.ai_assistant_frame.setFrameShadow(QFrame.Raised)
        self.ai_assistant_frame.setStyleSheet(
            "QFrame#ai_assistant_frame { border: 1px dashed #888; }"
        )
        self.ai_assistant_frame.setObjectName("ai_assistant_frame")
        self.ai_assistant_layout = QHBoxLayout(self.ai_assistant_frame)
        self.ai_assistant_layout.setContentsMargins(6, 5, 6, 5)
        self.ai_assistant_layout.setSpacing(8)
        
        # 左侧：标题
        self.ai_label = QLabel("🤖 AI 脚本助手")
        self.ai_label.setStyleSheet("font-weight: bold; color: #2E86AB; font-size: 12px;")
        self.ai_label.setToolTip("不会写脚本？让 AI 帮你生成，然后导入使用")
        
        # 中间拉伸
        self.ai_assistant_layout.addWidget(self.ai_label)
        self.ai_assistant_layout.addStretch()
        
        # 按钮 1：复制 Prompt
        self.ai_copy_btn = QPushButton("📋 复制 Prompt")
        self.ai_copy_btn.setToolTip("复制完整的 AI 脚本生成指令，粘贴给 AI 使用")
        self.ai_copy_btn.setMaximumWidth(120)
        self.ai_copy_btn.clicked.connect(self.copy_ai_prompt)
        
        # 按钮 2：导入 AI 脚本
        self.ai_import_btn = QPushButton("📥 导入 AI 脚本")
        self.ai_import_btn.setToolTip("把 AI 返回的 JSON 脚本粘贴进来，自动校验并导入")
        self.ai_import_btn.setMaximumWidth(120)
        self.ai_import_btn.clicked.connect(self.import_ai_script)
        
        self.ai_assistant_layout.addWidget(self.ai_copy_btn)
        self.ai_assistant_layout.addWidget(self.ai_import_btn)
        
        # 执行方式框架
        self.exec_frame = QGroupBox("")
        self.exec_layout = QVBoxLayout(self.exec_frame)
        self.exec_layout.setContentsMargins(8, 8, 8, 8)
        self.exec_layout.setSpacing(3)
        
        # 脚本选择框架
        self.script_select_frame = QFrame()
        self.script_select_layout = QHBoxLayout(self.script_select_frame)
        self.script_select_layout.setContentsMargins(3, 3, 3, 3)
        self.script_select_layout.setSpacing(3)
        
        self.script_label = QLabel("脚本：")
        
        self.script_combobox = QComboBox()
        self.script_combobox.setMinimumWidth(90)  # 与方案选择框一致
        self.script_combobox.setMaximumWidth(110)  # 与方案选择框一致
        # 启用自定义上下文菜单
        self.script_combobox.setContextMenuPolicy(Qt.CustomContextMenu)
        self.script_combobox.customContextMenuRequested.connect(self.show_scheme_context_menu)
        # 连接当前索引变化信号，更新显示样式（变化时自动加载脚本）
        self.script_combobox.currentIndexChanged.connect(self.on_scheme_changed)
        # 连接 activated 信号：用户选中当前项再回车时也触发强制重载
        self.script_combobox.activated.connect(self.use_scheme)
        
        # 添加打开文件夹按钮
        self.script_open_folder_btn = QPushButton("打开")
        self.script_open_folder_btn.setMaximumWidth(45)
        self.script_open_folder_btn.setToolTip("打开脚本所在文件夹")
        self.script_open_folder_btn.clicked.connect(self._open_script_folder)
        
        # 添加开始监控按钮
        self.start_monitor_exec_btn = QPushButton("开始监控")
        self.start_monitor_exec_btn.setMaximumWidth(80)
        self.start_monitor_exec_btn.clicked.connect(self.start_monitoring)
        
        # 添加置顶按钮（默认已置顶，初始文字为"取消置顶"）
        self.always_on_top_btn = QPushButton("取消置顶")
        self.always_on_top_btn.setMaximumWidth(75)
        self.always_on_top_btn.clicked.connect(self.toggle_always_on_top)
        
        
        self.script_select_layout.addWidget(self.script_label)
        self.script_select_layout.addWidget(self.script_combobox)
        self.script_select_layout.addWidget(self.script_open_folder_btn)
        self.script_select_layout.addWidget(self.start_monitor_exec_btn)
        self.script_select_layout.addStretch()
        self.script_select_layout.addWidget(self.always_on_top_btn)
        
        # 模式选择
        self.mode_select_frame = QFrame()
        self.mode_select_layout = QHBoxLayout(self.mode_select_frame)
        self.mode_select_layout.setContentsMargins(3, 3, 3, 3)
        self.mode_select_layout.setSpacing(3)
        
        self.mode_label = QLabel("模式：")
        
        self.mode_combobox = QComboBox()
        self.mode_combobox.addItems(["普通模式", "数据模式"])
        self.mode_combobox.setMinimumWidth(90)  # 最小宽度为最大宽度减20
        self.mode_combobox.setMaximumWidth(90)
        # 连接模式切换信号
        self.mode_combobox.currentTextChanged.connect(self.on_mode_changed)
        
        self.load_data_btn = QPushButton("加载数据")
        self.load_data_btn.setMaximumWidth(75)
        self.load_data_btn.clicked.connect(self.load_data)

        self.show_data_btn = QPushButton("展示数据")
        self.show_data_btn.setMaximumWidth(75)
        self.show_data_btn.clicked.connect(self.show_data)
        
        self.mode_select_layout.addWidget(self.mode_label)
        self.mode_select_layout.addWidget(self.mode_combobox)
        self.mode_select_layout.addWidget(self.load_data_btn)
        self.mode_select_layout.addWidget(self.show_data_btn)
        # 添加当前执行行显示
        self.mode_select_layout.addWidget(self.current_row_label)
        self.mode_select_layout.addStretch()
        
        
        # 执行模式
        self.exec_mode_frame = QFrame()
        self.exec_mode_layout = QHBoxLayout(self.exec_mode_frame)
        self.exec_mode_layout.setContentsMargins(3, 3, 3, 3)
        self.exec_mode_layout.setSpacing(3)
        
        self.exec_mode_var = "count"
        
        self.interval_radio = QRadioButton("间隔")
        self.interval_radio.toggled.connect(self.set_exec_mode)
        
        self.interval_entry = QLineEdit("2000")
        self.interval_entry.setMaximumWidth(70)
        self.interval_entry.setAlignment(Qt.AlignCenter)
        self.interval_entry.setInputMethodHints(Qt.ImhDigitsOnly)
        
        self.interval_label = QLabel("毫秒(循环)  ")
        
        self.count_radio = QRadioButton("执行")
        self.count_radio.setChecked(True)
        self.count_radio.toggled.connect(self.set_exec_mode)
        
        self.count_entry = QLineEdit("1")
        self.count_entry.setMaximumWidth(70)
        self.count_entry.setAlignment(Qt.AlignCenter)
        self.count_entry.setInputMethodHints(Qt.ImhDigitsOnly)
        
        self.count_label = QLabel("次数")
        
        self.line_by_line_radio = QRadioButton("逐行")
        self.line_by_line_radio.toggled.connect(self.set_exec_mode)
        self.line_by_line_radio.setVisible(False)  # 默认普通模式下隐藏，逐行只对数据模式有意义
        
        self.exec_mode_layout.addWidget(self.interval_radio)
        self.exec_mode_layout.addWidget(self.interval_entry)
        self.exec_mode_layout.addWidget(self.interval_label)
        self.exec_mode_layout.addWidget(self.count_radio)
        self.exec_mode_layout.addWidget(self.count_entry)
        self.exec_mode_layout.addWidget(self.count_label)
        self.exec_mode_layout.addWidget(self.line_by_line_radio)
        self.exec_mode_layout.addStretch()

        # ================================================================
        # 定时启动框架（方案 A：进程内 QTimer 调度）
        # ================================================================
        self.schedule_frame = QFrame()
        self.schedule_layout = QVBoxLayout(self.schedule_frame)
        self.schedule_layout.setContentsMargins(3, 3, 3, 3)
        self.schedule_layout.setSpacing(3)

        # 第一行：复选框 + 模式选择（按钮间加 padding）
        self.schedule_row1 = QHBoxLayout()
        self.schedule_row1.setSpacing(3)

        self.schedule_enable_cb = QCheckBox("定时启动")
        self.schedule_enable_cb.toggled.connect(self._on_schedule_toggled)
        self.schedule_row1.addWidget(self.schedule_enable_cb)

        self.schedule_row1.addSpacing(20)  # 定时启动 ↔ 模式选择 padding

        self.schedule_once_radio = QRadioButton("一次性")
        self.schedule_once_radio.setChecked(True)
        self.schedule_daily_radio = QRadioButton("每天")
        self.schedule_weekly_radio = QRadioButton("每周")
        self.schedule_mode_group = QButtonGroup(self)
        self.schedule_mode_group.addButton(self.schedule_once_radio, 0)
        self.schedule_mode_group.addButton(self.schedule_daily_radio, 1)
        self.schedule_mode_group.addButton(self.schedule_weekly_radio, 2)
        self.schedule_mode_group.buttonClicked.connect(self._on_schedule_mode_changed)

        self.schedule_row1.addWidget(self.schedule_once_radio)
        self.schedule_row1.addSpacing(15)  # 模式按钮间 padding
        self.schedule_row1.addWidget(self.schedule_daily_radio)
        self.schedule_row1.addSpacing(15)
        self.schedule_row1.addWidget(self.schedule_weekly_radio)
        self.schedule_row1.addStretch()

        # 第二行：时间 + 日期（平分）
        self.schedule_row2 = QHBoxLayout()
        self.schedule_row2.setSpacing(6)

        self.schedule_time_label = QLabel("时间：")
        self.schedule_time_edit = QTimeEdit()
        self.schedule_time_edit.setDisplayFormat("HH:mm:ss")
        self.schedule_time_edit.setTime(QTime(9, 0, 0))
        self.schedule_row2.addWidget(self.schedule_time_label)
        self.schedule_row2.addWidget(self.schedule_time_edit, 1)  # stretch=1 平分

        self.schedule_date_label = QLabel("日期：")
        self.schedule_date_edit = QDateEdit()
        self.schedule_date_edit.setDisplayFormat("yyyy-MM-dd")
        self.schedule_date_edit.setCalendarPopup(True)
        self.schedule_date_edit.setDate(QDate.currentDate())
        self.schedule_row2.addWidget(self.schedule_date_label)
        self.schedule_row2.addWidget(self.schedule_date_edit, 1)  # stretch=1 平分

        # 第三行：周几（下拉框加宽）
        self.schedule_row2b = QHBoxLayout()
        self.schedule_row2b.setSpacing(3)
        self.schedule_weekday_label = QLabel("周几：")
        self.schedule_weekday_combo = QComboBox()
        self.schedule_weekday_combo.addItems(["周一", "周二", "周三", "周四", "周五", "周六", "周日"])
        self.schedule_weekday_combo.setMinimumWidth(110)
        self.schedule_row2b.addWidget(self.schedule_weekday_label)
        self.schedule_row2b.addWidget(self.schedule_weekday_combo)
        self.schedule_row2b.addStretch()

        # 第四行：状态 + 单个 toggle 按钮
        self.schedule_row3 = QHBoxLayout()
        self.schedule_row3.setSpacing(3)

        self.schedule_status_label = QLabel("状态：未启动")
        self.schedule_status_label.setStyleSheet("color: #888888;")
        self.schedule_row3.addWidget(self.schedule_status_label, 1)

        # 合并为一个按钮 — 启动时显示"取消定时"，未启动时显示"启动定时"
        self.schedule_toggle_btn = QPushButton("启动定时")
        self.schedule_toggle_btn.setMaximumWidth(100)
        self.schedule_toggle_btn.clicked.connect(self._on_schedule_toggle)
        self.schedule_row3.addWidget(self.schedule_toggle_btn)

        self.schedule_layout.addLayout(self.schedule_row1)

        # 详细设置容器（勾选"定时启动" checkbox 才显示）
        self.schedule_detail_frame = QFrame()
        self.schedule_detail_layout = QVBoxLayout(self.schedule_detail_frame)
        self.schedule_detail_layout.setContentsMargins(0, 0, 0, 0)
        self.schedule_detail_layout.setSpacing(3)
        self.schedule_detail_layout.addLayout(self.schedule_row2)
        self.schedule_detail_layout.addLayout(self.schedule_row2b)
        self.schedule_detail_layout.addLayout(self.schedule_row3)
        self.schedule_detail_frame.setVisible(False)  # 默认隐藏，主页面清爽

        self.schedule_layout.addWidget(self.schedule_detail_frame)

        # 调度 timer（500ms tick — 检查当前时间是否 >= next_run）
        self._schedule_timer = QTimer(self)
        self._schedule_timer.setInterval(500)
        self._schedule_timer.timeout.connect(self._schedule_tick)
        self._schedule_next_run = None  # datetime 或 None

        # 热键设置
        # self.hotkey_set_frame = QFrame()
        # self.hotkey_set_layout = QHBoxLayout(self.hotkey_set_frame)
        # self.hotkey_set_layout.setContentsMargins(3, 3, 3, 3)
        # self.hotkey_set_layout.setSpacing(3)
        
        # self.hotkey_set_label = QLabel("热键：")
        
        # self.hotkey_set_entry = QLineEdit("F10")
        # self.hotkey_set_entry.setMaximumWidth(120)
        # self.hotkey_set_entry.setAlignment(Qt.AlignCenter)
        # self.hotkey_set_entry.installEventFilter(self)

        
        # self.hotkey_set_layout.addWidget(self.hotkey_set_label)
        # self.hotkey_set_layout.addWidget(self.hotkey_set_entry)
        # self.hotkey_set_layout.addStretch()
        
        
        # # 下一行按钮（用于逐行模式）
        # self.next_line_btn = QPushButton("下一行")
        # self.next_line_btn.setMaximumHeight(25)
        # self.next_line_btn.clicked.connect(self.execute_next_line)
        # self.next_line_btn.setEnabled(False)
        #==================================================================
        
        
        # 热键设置
        self.start_btn_frame = QFrame()
        self.start_btn_layout = QHBoxLayout(self.start_btn_frame)
        self.start_btn_layout.setContentsMargins(3, 3, 3, 3)
        self.start_btn_layout.setSpacing(3)
        
        # 开始执行按钮
        self.start_btn = QPushButton("开始执行")
        self.start_btn.clicked.connect(self.start_execution)

        # 暂停按钮（独立于 start_btn，执行前禁用）
        self.pause_btn = QPushButton("暂停")
        self.pause_btn.setEnabled(False)
        self.pause_btn.clicked.connect(self.toggle_pause)

        
        self.start_btn_label = QLabel("热键：")
        
        self.start_btn_entry = QLineEdit("F10")
        self.start_btn_entry.setMaximumWidth(60)
        self.start_btn_entry.setAlignment(Qt.AlignCenter)
        self.start_btn_entry.setInputMethodHints(Qt.ImhLatinOnly)  # 热键拾取：锁拉丁字母，关中文 IME
        self.start_btn_entry.installEventFilter(self)

        # 回放速度倍率
        self.speed_label = QLabel("速度：")
        self.speed_combobox = QComboBox()
        self.speed_combobox.addItems(["0.5x", "1x", "1.5x", "2x", "3x", "5x", "10x"])
        self.speed_combobox.setCurrentText("1x")
        self.speed_combobox.setMaximumWidth(75)
        self.speed_combobox.setToolTip("回放速度倍率：0.5x = 放慢一倍，2x = 加速一倍")
        
        self.start_btn_layout.addWidget(self.start_btn_label)
        self.start_btn_layout.addWidget(self.start_btn_entry)
        self.start_btn_layout.addWidget(self.speed_label)
        self.start_btn_layout.addWidget(self.speed_combobox)
        self.start_btn_layout.addWidget(self.start_btn, 1)
        self.start_btn_layout.addWidget(self.pause_btn)
        self.start_btn_layout.addStretch()
        
        
        self.next_line_frame = QFrame()
        self.next_line_layout = QHBoxLayout(self.next_line_frame)
        self.next_line_layout.setContentsMargins(3, 3, 3, 3)
        self.next_line_layout.setSpacing(3)
        
        # 下一行按钮（用于逐行模式）
        self.next_line_btn = QPushButton("下一行")
		# self.next_line_btn.setMaximumHeight(25)
        self.next_line_btn.clicked.connect(self.execute_next_line)
		# self.next_line_btn.setEnabled(False)
        self.next_line_btn.setVisible(False)  # 默认普通模式下隐藏
        
        self.next_line_label = QLabel("热键：")
        self.next_line_label.setVisible(False)  # 默认普通模式下隐藏
        
        self.next_line_entry = QLineEdit("F12")
        self.next_line_entry.setMaximumWidth(60)
        self.next_line_entry.setAlignment(Qt.AlignCenter)
        self.next_line_entry.setInputMethodHints(Qt.ImhLatinOnly)  # 热键拾取：锁拉丁字母，关中文 IME
        self.next_line_entry.installEventFilter(self)
        self.next_line_entry.setVisible(False)  # 默认普通模式下隐藏

        
        self.next_line_layout.addWidget(self.next_line_label)
        self.next_line_layout.addWidget(self.next_line_entry)
        self.next_line_layout.addWidget(self.next_line_btn, 1)
        self.next_line_layout.addStretch()
        #===================================================================
        
        # 添加执行方式组件
        self.exec_layout.addWidget(self.script_select_frame)
        self.exec_layout.addWidget(self.mode_select_frame)
        self.exec_layout.addWidget(self.exec_mode_frame)
        self.exec_layout.addWidget(self.schedule_frame)   # ← 定时启动
        # self.exec_layout.addWidget(self.start_btn)
        self.exec_layout.addWidget(self.next_line_frame)
        self.exec_layout.addWidget(self.start_btn_frame)
        
        
        #----------------------------------------------------------------
        # 创建QTabWidget
        self.tab_widget = QTabWidget()
        
        # 创建操作步骤tab页面
        self.steps_tab = QWidget()
        self.steps_tab_layout = QVBoxLayout(self.steps_tab)
        self.steps_tab_layout.setContentsMargins(2, 2, 2, 2)
        self.steps_tab_layout.setSpacing(2)
        
        # 创建执行方式tab页面
        self.exec_tab = QWidget()
        self.exec_tab_layout = QVBoxLayout(self.exec_tab)
        self.exec_tab_layout.setContentsMargins(2, 2, 2, 2)
        self.exec_tab_layout.setSpacing(2)
        
        # 将操作步骤组件添加到步骤tab页面
        self.steps_tab_layout.addWidget(self.scheme_frame)
        self.steps_tab_layout.addWidget(self.mouse_pos_frame)
        self.steps_tab_layout.addWidget(self.mouse_move_frame)
        self.steps_tab_layout.addWidget(self.step_frame)
        self.steps_tab_layout.addWidget(self.mouse_click_frame)
        self.steps_tab_layout.addWidget(self.keyboard_frame)
        self.steps_tab_layout.addWidget(self.wait_frame)
        self.steps_tab_layout.addWidget(self.hotkey_frame)
        self.steps_tab_layout.addWidget(self.text_frame)
        self.steps_tab_layout.addWidget(self.clipboard_frame)
        self.steps_tab_layout.addWidget(self.loop_frame)
        self.steps_tab_layout.addWidget(self.screenshot_frame)
        self.steps_tab_layout.addWidget(self.ai_assistant_frame)
        self.steps_tab_layout.addStretch()
        
        # 将执行方式组件添加到执行tab页面
        self.exec_tab_layout.addWidget(self.exec_frame)

        # 使用说明按钮（左下角，点击弹出对话框）
        _usage_row = QHBoxLayout()
        self.usage_btn = QPushButton("📖 使用说明")
        self.usage_btn.setToolTip("弹出使用说明对话框")
        self.usage_btn.clicked.connect(self.show_usage_instructions)
        _usage_row.addWidget(self.usage_btn)  # 左对齐
        _usage_row.addStretch()                # 右侧空白
        self.exec_tab_layout.addLayout(_usage_row)

        self.exec_tab_layout.addStretch()
        
        # 添加tab页面到QTabWidget
        self.tab_widget.addTab(self.exec_tab, "执行方式")
        self.tab_widget.addTab(self.steps_tab, "脚本编辑")

        # ============================================
        # 创建第 3 个 Tab：录制功能（主题对齐版）
        # ============================================
        self.recorder_tab = QWidget()
        self.recorder_tab_layout = QVBoxLayout(self.recorder_tab)
        self.recorder_tab_layout.setContentsMargins(2, 2, 2, 2)
        self.recorder_tab_layout.setSpacing(2)

        # —— 控制区 ——
        self.recorder_control_frame = QFrame()
        self.recorder_control_frame.setFrameShape(QFrame.StyledPanel)
        self.recorder_control_frame.setFrameShadow(QFrame.Raised)
        self.recorder_control_layout = QHBoxLayout(self.recorder_control_frame)
        self.recorder_control_layout.setContentsMargins(3, 3, 3, 3)
        self.recorder_control_layout.setSpacing(3)

        self.rec_start_btn = QPushButton("录制")
        self.rec_start_btn.clicked.connect(self._on_rec_start)

        self.rec_pause_btn = QPushButton("暂停")
        self.rec_pause_btn.setEnabled(False)
        self.rec_pause_btn.clicked.connect(self._on_rec_pause)

        self.rec_stop_btn = QPushButton("停止")
        self.rec_stop_btn.setEnabled(False)
        self.rec_stop_btn.clicked.connect(self._on_rec_stop)

        self.recorder_control_layout.addWidget(self.rec_start_btn, 1)
        self.recorder_control_layout.addWidget(self.rec_pause_btn, 1)
        self.recorder_control_layout.addWidget(self.rec_stop_btn, 1)

        self.recorder_tab_layout.addWidget(self.recorder_control_frame)

        # —— 选项区 ——
        self.recorder_option_frame = QFrame()
        self.recorder_option_frame.setFrameShape(QFrame.StyledPanel)
        self.recorder_option_frame.setFrameShadow(QFrame.Raised)
        self.recorder_option_layout = QHBoxLayout(self.recorder_option_frame)
        self.recorder_option_layout.setContentsMargins(3, 3, 3, 3)
        self.recorder_option_layout.setSpacing(3)

        self.rec_minimize_check = QCheckBox("录制时自动最小化程序")
        self.rec_minimize_check.setChecked(True)
        self.rec_minimize_check.setToolTip("开启后，开始录制会把程序最小化到任务栏，避免鼠标误点到程序界面")

        self.rec_reset_btn = QPushButton("↺ 恢复默认")
        self.rec_reset_btn.setFixedWidth(110)
        self.rec_reset_btn.setToolTip("把 4 个录制参数恢复成程序默认值")
        self.rec_reset_btn.clicked.connect(self._on_rec_reset_defaults)

        self.recorder_option_layout.addWidget(self.rec_minimize_check)
        self.recorder_option_layout.addStretch()
        self.recorder_option_layout.addWidget(self.rec_reset_btn)

        self.recorder_tab_layout.addWidget(self.recorder_option_frame)

        # —— 录制参数区（P3：防抖阈值可配置）——
        self.recorder_params_frame = QFrame()
        self.recorder_params_layout = QVBoxLayout(self.recorder_params_frame)
        self.recorder_params_layout.setContentsMargins(8, 12, 8, 8)
        self.recorder_params_layout.setSpacing(6)

        # 辅助：构造一行 "标签 + 滑动条 + 值"
        def _build_slider_row(label_text, tooltip, vmin, vmax, default, suffix, single_step=1):
            row = QHBoxLayout()
            row.setContentsMargins(0, 0, 0, 0)
            row.setSpacing(8)
            lbl = QLabel(label_text)
            lbl.setFixedWidth(100)
            lbl.setToolTip(tooltip)
            sld = QSlider(Qt.Horizontal)
            sld.setRange(vmin, vmax)
            sld.setValue(default)
            sld.setSingleStep(single_step)
            sld.setToolTip(tooltip)
            val = QLabel(str(default) + suffix)
            val.setFixedWidth(70)
            val.setAlignment(Qt.AlignRight | Qt.AlignVCenter)
            val.setStyleSheet("color: #0055aa; font-weight: bold;")
            row.addWidget(lbl)
            row.addWidget(sld, 1)
            row.addWidget(val)
            self.recorder_params_layout.addLayout(row)
            # 返回 (slider, val_label) 方便后面 connect
            return sld, val

        # 1. 移动防抖（px）
        self.rec_dist_slider, self.rec_dist_val = _build_slider_row(
            "移动防抖", "两次鼠标移动坐标变化小于此值视为抖动，不记录。越小越精确，越大压缩越狠",
            1, 100, Recorder._default_MOVE_DIST_THRESHOLD, " px", 1)

        # 2. 时间防抖（ms）
        self.rec_time_slider, self.rec_time_val = _build_slider_row(
            "时间防抖", "两次鼠标移动间隔小于此值视为抖动，不记录",
            0, 2000, Recorder._default_MOVE_TIME_THRESHOLD, " ms", 50)

        # 3. 字符合并（ms）
        self.rec_keygap_slider, self.rec_keygap_val = _build_slider_row(
            "字符合并", "可打印按键间隔超过此值时，把已缓冲的字符合并成一个 text step",
            50, 2000, Recorder._default_KEY_GAP, " ms", 50)

        # 4. 双击判定（ms）
        self.rec_double_slider, self.rec_double_val = _build_slider_row(
            "双击判定", "两次同坐标同按键的 click 间隔小于此值合并为双击",
            100, 1000, Recorder._default_DOUBLE_CLICK_MS, " ms", 50)

        self.recorder_tab_layout.addWidget(self.recorder_params_frame)

        # —— 状态区 ——
        self.recorder_status_frame = QFrame()
        self.recorder_status_frame.setFrameShape(QFrame.StyledPanel)
        self.recorder_status_frame.setFrameShadow(QFrame.Raised)
        self.recorder_status_layout = QHBoxLayout(self.recorder_status_frame)
        self.recorder_status_layout.setContentsMargins(3, 3, 3, 3)
        self.recorder_status_layout.setSpacing(3)

        self.rec_status_label = QLabel("状态：空闲")
        self.rec_status_label.setStyleSheet("color: #000000;")
        self.rec_time_label = QLabel("时长：00:00:00")
        self.rec_time_label.setStyleSheet("color: #000000;")
        self.rec_steps_label = QLabel("步骤：0")
        self.rec_steps_label.setStyleSheet("color: #000000;")

        self.recorder_status_layout.addWidget(self.rec_status_label)
        self.recorder_status_layout.addSpacing(20)
        self.recorder_status_layout.addWidget(self.rec_time_label)
        self.recorder_status_layout.addSpacing(20)
        self.recorder_status_layout.addWidget(self.rec_steps_label)
        self.recorder_status_layout.addStretch()

        self.recorder_tab_layout.addWidget(self.recorder_status_frame)

        # 弹性占位，不让录制 tab 把窗口撑宽
        self.recorder_tab_layout.addStretch()

        # —— 操作按钮区 ——
        self.recorder_action_frame = QFrame()
        self.recorder_action_frame.setFrameShape(QFrame.StyledPanel)
        self.recorder_action_frame.setFrameShadow(QFrame.Raised)
        self.recorder_action_layout = QHBoxLayout(self.recorder_action_frame)
        self.recorder_action_layout.setContentsMargins(3, 3, 3, 3)
        self.recorder_action_layout.setSpacing(3)

        self.rec_replay_btn = QPushButton("回放已录制")
        self.rec_replay_btn.setToolTip("立即回放刚才录制的步骤")
        self.rec_replay_btn.clicked.connect(self._on_rec_replay)

        self.rec_save_btn = QPushButton("保存为新方案")
        self.rec_save_btn.clicked.connect(self._on_rec_save)

        self.rec_clear_btn = QPushButton("清空录制")
        self.rec_clear_btn.clicked.connect(self._on_rec_clear)

        self.recorder_action_layout.addWidget(self.rec_replay_btn)
        self.recorder_action_layout.addWidget(self.rec_save_btn)
        self.recorder_action_layout.addStretch()
        self.recorder_action_layout.addWidget(self.rec_clear_btn)

        self.recorder_tab_layout.addWidget(self.recorder_action_frame)

        # —— 底部提示（最下边一行，不再撑宽上面任何一行）——
        self.rec_hotkey_hint = QLabel(
            "快捷键：Ctrl+Alt+F9 录制    Ctrl+Alt+F10 暂停    Ctrl+Alt+F11 停止    "
            "步骤实时显示在左侧「脚本编辑」tab 的代码预览区"
        )
        self.rec_hotkey_hint.setStyleSheet("color: #666666;")
        self.rec_hotkey_hint.setWordWrap(True)  # 关键：让长文字自动换行，不要撑宽 tab
        self.recorder_tab_layout.addWidget(self.rec_hotkey_hint)

        # 添加录制 tab 到主 QTabWidget（顺序：执行方式 → 脚本编辑 → 录制功能 → 剪贴板捕获 → 使用说明）
        self.tab_widget.addTab(self.recorder_tab, "录制功能")

        # —— 初始化 Recorder 实例 ——
        self.recorder = Recorder(self)
        self._rec_debounce = None       # debounce timer
        self._rec_status_timer = None   # 1s 时长刷新 timer

        # —— 4 个滑动条：连到 Recorder setter + 同步更新右侧值显示 ——
        def _bind_slider(slider, val_label, suffix, setter):
            def _on(v):
                setter(v)
                val_label.setText(str(v) + suffix)
            slider.valueChanged.connect(_on)

        _bind_slider(self.rec_dist_slider, self.rec_dist_val, " px",    self.recorder.set_move_dist_threshold)
        _bind_slider(self.rec_time_slider, self.rec_time_val, " ms",    self.recorder.set_move_time_threshold)
        _bind_slider(self.rec_keygap_slider, self.rec_keygap_val, " ms", self.recorder.set_key_gap)
        _bind_slider(self.rec_double_slider, self.rec_double_val, " ms", self.recorder.set_double_click_ms)

        # 创建剪贴板捕获tab页面
        self.clipboard_capture_tab = QWidget()
        self.clipboard_capture_layout = QVBoxLayout(self.clipboard_capture_tab)
        self.clipboard_capture_layout.setContentsMargins(2, 2, 2, 2)
        self.clipboard_capture_layout.setSpacing(2)
        
        # 循环控制区域
        self.cycle_control_frame = QFrame()
        self.cycle_control_frame.setFrameShape(QFrame.StyledPanel)
        self.cycle_control_frame.setFrameShadow(QFrame.Raised)
        self.cycle_control_layout = QHBoxLayout(self.cycle_control_frame)
        self.cycle_control_layout.setContentsMargins(3, 3, 3, 3)
        self.cycle_control_layout.setSpacing(3)
        
        self.start_monitor_btn = QPushButton("开始监控")
        self.start_monitor_btn.setMaximumWidth(80)
        self.stop_monitor_btn = QPushButton("停止监控")
        self.stop_monitor_btn.setMaximumWidth(80)
        self.reset_btn = QPushButton("重置")
        self.reset_btn.setMaximumWidth(60)
        self.clear_btn = QPushButton("清空")
        self.clear_btn.setMaximumWidth(60)
        
        self.cycle_control_layout.addWidget(self.start_monitor_btn)
        self.cycle_control_layout.addWidget(self.stop_monitor_btn)
        self.cycle_control_layout.addWidget(self.reset_btn)
        self.cycle_control_layout.addWidget(self.clear_btn)
        self.cycle_control_layout.addStretch()
        
        # 捕获内容区域
        self.capture_content_frame = QFrame()
        self.capture_content_frame.setFrameShape(QFrame.StyledPanel)
        self.capture_content_frame.setFrameShadow(QFrame.Raised)
        self.capture_content_layout = QVBoxLayout(self.capture_content_frame)
        self.capture_content_layout.setContentsMargins(3, 3, 3, 3)
        self.capture_content_layout.setSpacing(3)
        
        self.capture_content_label = QLabel("捕获内容：")
        self.capture_content_label.setStyleSheet("color: #000000;")
        
        self.capture_content_list = QListWidget()
        self.capture_content_list.setMinimumHeight(100)
        
        self.capture_content_layout.addWidget(self.capture_content_label)
        self.capture_content_layout.addWidget(self.capture_content_list)
        
        # 模板编辑区域
        self.template_edit_frame = QFrame()
        self.template_edit_frame.setFrameShape(QFrame.StyledPanel)
        self.template_edit_frame.setFrameShadow(QFrame.Raised)
        self.template_edit_layout = QVBoxLayout(self.template_edit_frame)
        self.template_edit_layout.setContentsMargins(3, 3, 3, 3)
        self.template_edit_layout.setSpacing(3)
        
        # 预设模板
        self.preset_template_layout = QHBoxLayout()
        self.preset_template_label = QLabel("预设模板：")
        self.preset_template_label.setStyleSheet("color: #000000;")
        self.preset_template_combobox = QComboBox()
        self.preset_template_combobox.addItems([
            "{1}_{2}_{3}",  # 姓名_代码_身份证
            "{1}_{2}",      # 姓名_代码
            "{2}_{1}",      # 代码_姓名
            "{1}_111_{2}",  # 姓名_111_代码
            "{1}-{2}-{3}",  # 姓名-代码-身份证
            "{1},{2},{3}",  # 姓名,代码,身份证
            "[{1}]{2}({3})"  # [姓名]代码(身份证)
        ])
        self.preset_template_combobox.setMinimumWidth(200)
        self.preset_template_combobox.setMaximumWidth(300)
        
        self.preset_template_layout.addWidget(self.preset_template_label)
        self.preset_template_layout.addWidget(self.preset_template_combobox)
        self.preset_template_layout.addStretch()
        
        # 模板编辑
        self.template_input_layout = QHBoxLayout()
        self.template_input_label = QLabel("模板编辑：")
        self.template_input_label.setStyleSheet("color: #000000;")
        self.template_input = QLineEdit()
        self.template_input.setText("{1}_{2}_{3}")
        self.template_input.setMinimumWidth(200)
        self.save_template_btn = QPushButton("保存模板")
        self.save_template_btn.setMinimumWidth(70)
        
        self.template_input_layout.addWidget(self.template_input_label)
        self.template_input_layout.addWidget(self.template_input)
        self.template_input_layout.addWidget(self.save_template_btn)
        self.template_input_layout.addStretch()
        
        # 占位符按钮容器（使用滚动区域）
        self.placeholder_scroll_area = QScrollArea()
        self.placeholder_scroll_area.setWidgetResizable(True)
        self.placeholder_scroll_area.setMaximumHeight(60)
        self.placeholder_scroll_area.setHorizontalScrollBarPolicy(Qt.ScrollBarAsNeeded)
        self.placeholder_scroll_area.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        
        self.placeholder_container = QWidget()
        self.placeholder_container_layout = QHBoxLayout(self.placeholder_container)
        self.placeholder_container_layout.setContentsMargins(0, 0, 0, 0)
        self.placeholder_container_layout.setSpacing(3)
        
        self.placeholder_label = QLabel("占位符：")
        self.placeholder_label.setStyleSheet("color: #000000;")
        self.placeholder_btns = []
        
        self.separator_label = QLabel("分隔符：")
        self.separator_label.setStyleSheet("color: #000000;")
        self.separator_combobox = QComboBox()
        self.separator_combobox.addItems(["_", "-", ",", " ", "|"])
        self.separator_combobox.setMaximumWidth(60)
        
        # 先添加静态组件到布局
        self.placeholder_container_layout.addWidget(self.placeholder_label)
        self.placeholder_container_layout.addStretch()
        self.placeholder_container_layout.addWidget(self.separator_label)
        self.placeholder_container_layout.addWidget(self.separator_combobox)
        
        # 初始化占位符按钮（默认显示2个）
        self.update_placeholder_buttons(2)
        
        self.placeholder_scroll_area.setWidget(self.placeholder_container)
        
        # 实时预览
        self.preview_layout = QVBoxLayout()
        self.preview_label = QLabel("实时预览：")
        self.preview_label.setStyleSheet("color: #000000;")
        self.preview_text = QLabel("预览效果将显示在这里")
        self.preview_text.setStyleSheet("background-color: #f0f0f0; padding: 2px;")
        self.preview_text.setMinimumHeight(30)
        
        self.preview_layout.addWidget(self.preview_label)
        self.preview_layout.addWidget(self.preview_text)
        
        # 拼接按钮
        self.concat_btn = QPushButton("拼接并设置到剪贴板")
        self.concat_btn.setMinimumHeight(30)
        
        # 添加到模板编辑区域
        self.template_edit_layout.addLayout(self.preset_template_layout)
        self.template_edit_layout.addLayout(self.template_input_layout)
        self.template_edit_layout.addWidget(self.placeholder_scroll_area)
        self.template_edit_layout.addLayout(self.preview_layout)
        self.template_edit_layout.addWidget(self.concat_btn)
        
        # 添加所有区域到剪贴板捕获tab页面
        self.clipboard_capture_layout.addWidget(self.cycle_control_frame)
        self.clipboard_capture_layout.addWidget(self.capture_content_frame)
        self.clipboard_capture_layout.addWidget(self.template_edit_frame)
        self.clipboard_capture_layout.addStretch()
        
        # 添加剪贴板捕获tab页面到QTabWidget
        self.tab_widget.addTab(self.clipboard_capture_tab, "剪贴板捕获")
        
        # 使用说明已从 tab 改为按钮（在执行方式 tab 右下角），不再占一个 tab 位置
        # —— usage_tab 相关代码保留但不再 addTab，避免破坏其他引用 ——
        self.usage_tab = QWidget()

        # 连接tabBarClicked：切换到录制 tab 时刷新预览区
        self.tab_widget.tabBarClicked.connect(self.on_tab_clicked)
        
        # 连接剪贴板捕获tab页面的信号槽
        self.start_monitor_btn.clicked.connect(self.start_monitoring)
        self.stop_monitor_btn.clicked.connect(self.stop_monitoring)
        self.reset_btn.clicked.connect(self.reset_monitoring)
        self.clear_btn.clicked.connect(self.clear_capture_content)
        self.concat_btn.clicked.connect(self.concat_and_set_clipboard)
        self.save_template_btn.clicked.connect(self.save_template)
        self.preset_template_combobox.currentTextChanged.connect(self.on_preset_template_changed)
        self.preset_template_combobox.currentIndexChanged.connect(self.auto_save_scheme)
        self.template_input.textChanged.connect(self.update_preview)
        self.template_input.editingFinished.connect(self.save_template_settings)
        self.separator_combobox.currentTextChanged.connect(self.update_preview)
        
        # 初始化监控相关变量
        self.is_monitoring = False
        self.monitor_thread = None
        self.capture_content = []
        self.last_clipboard_content = ""
        
        # 连接信号槽
        # 使用QueuedConnection确保槽函数在主线程中执行，避免线程安全问题
        self.clipboard_updated.connect(self.on_clipboard_updated, Qt.QueuedConnection)
        
        # 添加QTabWidget到滚动布局
        self.scroll_layout.addWidget(self.tab_widget)
        self.scroll_layout.addStretch()
        
        # 设置滚动内容
        self.scroll_area.setWidget(self.scroll_content)
        
        # 添加滚动区域到步骤布局
        self.steps_layout.addWidget(self.scroll_area)
        
        # 添加框架到主布局
        self.main_layout.addWidget(self.code_frame, 1)
        self.main_layout.addWidget(self.steps_frame, 0)
        
        # 左侧代码预览区 + 右侧步骤编辑区的宽度分配
        self.code_frame.setMinimumWidth(560)   # 代码显示区（更宽）
        self.steps_frame.setMinimumWidth(300)  # 右侧步骤编辑区（让出空间给左侧）
        
        # 初始窗口尺寸，让代码区更宽裕
        self.resize(1150, 750)
        self.setMinimumSize(1000, 650)
        
        # 初始化全局热键监听器
        self.hotkey_listener = None
        self.currently_pressed_keys = set()
        # 使用QTimer.singleShot推迟到事件循环启动后执行，避免线程安全问题
        QTimer.singleShot(0, self.start_global_hotkey_listener)
        
        # 强制设置热键为F10，确保界面显示正确
        self.start_btn_entry.setText("F10")
        
        # 启动鼠标位置实时更新定时器 - 推迟到事件循环启动后执行，避免线程安全问题
        self.mouse_position_timer = None
        QTimer.singleShot(0, self.start_mouse_position_timer)
        
        # 更新方案列表 - 推迟到事件循环启动后执行，避免线程安全问题
        QTimer.singleShot(0, self.update_scheme_list)
        
        # 添加完整样式表
        self.setStyleSheet('''
            /* 主窗口样式 */
            QMainWindow {
                background-color: #f8f9fa;
            }
            
            /* 标签样式 */
            QLabel {
                font-family: "Microsoft YaHei", sans-serif;
                font-size: 7.5pt;
                color: #333333;
                padding: 1px 0;
            }
            
            /* 按钮样式 */
            QPushButton {
                font-family: "Microsoft YaHei", sans-serif;
                font-size: 7.5pt;
                color: #333333;
                background-color: #e9ecef;
                border: 1px solid #ced4da;
                border-radius: 4px;
                padding: 2px 4px;
                min-width: 40px;
                min-height: 18px;
            }
            
            QPushButton:hover {
                background-color: #dee2e6;
                border: 1px solid #adb5bd;
            }
            
            /* 输入框样式 */
            QLineEdit {
                font-family: "Microsoft YaHei", sans-serif;
                font-size: 7.5pt;
                color: #333333;
                background-color: #ffffff;
                border: 1px solid #ced4da;
                border-radius: 4px;
                padding: 2px 4px;
                min-height: 18px;
                text-align: center;
            }
            
            /* 下拉框样式 */
            QComboBox {
                font-family: "Microsoft YaHei", sans-serif;
                font-size: 7.5pt;
                color: #333333;
                background-color: #ffffff;
                border: 1px solid #ced4da;
                border-radius: 4px;
                padding: 2px 4px;
                min-height: 18px;
            }
            
            /* 复选框和单选按钮样式 */
            QCheckBox, QRadioButton {
                font-family: "Microsoft YaHei", sans-serif;
                font-size: 7.5pt;
                color: #333333;
                spacing: 3px;
            }
            
            /* 文本框样式 - 执行代码区域 */
            QTextEdit {
                background-color: #d1e7ff;
                font-family: "Courier New", monospace;
                font-size: 8pt;
                color: #333333;
                border: 1px solid #ced4da;
                border-radius: 4px;
                padding: 4px;
            }
            
            /* 框架样式 */
            QGroupBox {
                font-family: "Microsoft YaHei", sans-serif;
                font-size: 9pt;
                font-weight: bold;
                color: #333333;
                border: 1px solid #dee2e6;
                border-radius: 4px;
                margin-top: 6px;
                padding: 6px;
                background-color: #ffffff;
            }
            
            QGroupBox::title {
                subcontrol-origin: margin;
                left: 10px;
                top: -7px;
                background-color: #f8f9fa;
                padding: 0 8px;
                font-size: 8.5pt;
            }
            
            /* 滚动区域样式 */
            QScrollArea {
                border: 1px solid #dee2e6;
                border-radius: 4px;
                background-color: #ffffff;
            }
            
            /* 框架样式 - 操作行框架 */
            QFrame {
                border: 1px solid #dee2e6;
                border-radius: 4px;
                background-color: #ffffff;
                margin: 1px 0;
                padding: 3px;
            }
            
            /* 标签页样式 */
            QTabWidget {
                font-family: "Microsoft YaHei", sans-serif;
                background-color: #ffffff;
                border: 1px solid #dee2e6;
                border-radius: 4px;
            }
            
            QTabWidget::pane {
                border: none;
                background-color: #ffffff;
            }
            
            QTabBar::tab {
                font-size: 7.5pt;
                color: #333333;
                background-color: #e9ecef;
                border: 1px solid #dee2e6;
                border-bottom: none;
                border-top-left-radius: 4px;
                border-top-right-radius: 4px;
                padding: 4px 10px;
                margin-right: 1px;
            }
            
            QTabBar::tab:selected {
                background-color: #ffffff;
                border-bottom: 1px solid #ffffff;
            }
        ''')
        
        # 确保窗口显示在最前面
        self.show()
        self.raise_()
        self.activateWindow()

    # ============================================
    # 录制功能相关方法
    # ============================================

    def _on_rec_reset_defaults(self):
        """一键恢复录制参数默认值（slider.valueChanged 会自动联动 setter 和值标签）"""
        self.rec_dist_slider.setValue(Recorder._default_MOVE_DIST_THRESHOLD)
        self.rec_time_slider.setValue(Recorder._default_MOVE_TIME_THRESHOLD)
        self.rec_keygap_slider.setValue(Recorder._default_KEY_GAP)
        self.rec_double_slider.setValue(Recorder._default_DOUBLE_CLICK_MS)

    def _on_rec_start(self):
        """开始录制"""
        if self.recorder.get_state() != Recorder.STATE_IDLE:
            return
        # 1. 如果已有 steps，询问是否清空
        if self.steps:
            ret = QMessageBox.question(
                self, "开始录制",
                f"当前已有 {len(self.steps)} 个步骤，开始录制将直接追加到末尾。\n"
                f"若要清空重新录制，请先点击「清空录制」按钮。\n\n"
                f"是否继续？",
                QMessageBox.Yes | QMessageBox.No, QMessageBox.Yes
            )
            if ret == QMessageBox.No:
                return

        # 2. 全局热键监听器保持运行（录制快捷键 Ctrl+Shift+R/P/S 依赖它）
        #    但要在 on_global_key_release 里跳过执行热键（F10/Pause）

        # 3. 可选：最小化程序窗口
        if self.rec_minimize_check.isChecked():
            self.showMinimized()

        # 4. 启动 Recorder
        self.recorder.start()

        # 5. 播放"开始"提示音（高频短音）
        try: winsound.Beep(880, 120)
        except Exception: pass

        # 6. 启动 1s 时长刷新 timer
        self._rec_status_timer = QTimer(self)
        self._rec_status_timer.setInterval(1000)
        self._rec_status_timer.timeout.connect(self._refresh_rec_time)
        self._rec_status_timer.start()

    def _on_rec_pause(self):
        """暂停 / 继续"""
        state = self.recorder.get_state()
        if state == Recorder.STATE_RECORDING:
            self.recorder.pause()
            try: winsound.Beep(600, 150)  # 中频 = 暂停
            except Exception: pass
        elif state == Recorder.STATE_PAUSED:
            self.recorder.resume()
            try: winsound.Beep(1000, 150)  # 高频 = 继续
            except Exception: pass

    def _on_rec_stop(self):
        """停止录制"""
        # 1. 先 flush buffer 里可能残留的字符
        self.recorder._flush_key_buffer()
        # 2. 播放"停止"提示音（两连音）
        try:
            winsound.Beep(440, 100)
            winsound.Beep(440, 100)
        except Exception: pass
        # 3. 短暂延时让 postEvent 有机会被处理
        QTimer.singleShot(50, self._do_actual_rec_stop)

    @staticmethod
    def _filter_move_segments(steps):
        """
        段级压缩：把连续的 mouse_move 段压缩为极少的关键点。
        规则：
          1. 连续 move 段 ≤ 2 条 → 全保留（本来就少）
          2. 段 > 2 且首尾距离 < 15px → 全丢（手在原地晃悠）
          3. 段 > 2 且首尾距离 ≥ 15px → 只留首尾（中间路径省略）
          4. 如果段后面紧跟 click → 起点也丢（click 自带 move 到目标）
          5. 其他 step（wait/text/hotkey/scroll/click）不动
        """
        if not steps:
            return steps

        result = []
        i = 0
        while i < len(steps):
            if steps[i].get('type') != 'mouse_move':
                result.append(steps[i])
                i += 1
                continue

            # —— 找到连续的 mouse_move 段 ——
            seg_start = i
            while i < len(steps) and steps[i].get('type') == 'mouse_move':
                i += 1
            seg_end = i  # exclusive

            seg = steps[seg_start:seg_end]
            seg_len = len(seg)

            if seg_len <= 2:
                # 段太短，全保留
                result.extend(seg)
                continue

            # 检查段后面是不是紧跟 click（用 seg_end 即 i 位置）
            next_is_click = (i < len(steps) and steps[i].get('type') == 'mouse_click')

            # 首尾距离
            first = seg[0]
            last = seg[-1]
            dx = last['x'] - first['x']
            dy = last['y'] - first['y']
            dist = (dx * dx + dy * dy) ** 0.5

            if dist < 15:
                # 原地晃悠，全丢
                continue

            # 首尾距离够远，只保留关键点
            if next_is_click:
                # 后面紧跟 click → 起点也丢（click 会自动 move 到目标位置）
                result.append(last)
            else:
                # 保留首尾
                result.append(first)
                result.append(last)

        return result

    def _do_actual_rec_stop(self):
        """真正执行停止（延迟 50ms 后调用）"""
        self.recorder.stop()
        # 停止时长 timer
        if self._rec_status_timer:
            self._rec_status_timer.stop()
        # （listener 一直运行，无需重启）
        # 恢复窗口
        if self.isMinimized():
            self.showNormal()
            self.raise_()
        # —— 自动段级压缩 mouse_move 路径 ——
        before = len(self.steps)
        self.steps[:] = self._filter_move_segments(self.steps)
        after = len(self.steps)
        if after < before:
            # 有压缩效果 → 提示用户
            QMessageBox.information(
                self, "录制优化完成",
                f"已自动优化鼠标移动路径：\n\n"
                f"  压缩前：{before} 步\n"
                f"  压缩后：{after} 步\n"
                f"  减少了 {before - after} 个中间移动点\n\n"
                f"回放时鼠标会直接到目标位置，不再沿原始轨迹爬行。"
            )
        # 确保最后一次预览刷新（左侧代码预览区）
        self.update_code_text()

    def _on_rec_replay(self):
        """回放已录制的步骤"""
        if not self.steps:
            QMessageBox.information(self, "回放", "还没有录制任何步骤")
            return
        if self.recorder.get_state() != Recorder.STATE_IDLE:
            QMessageBox.warning(self, "回放", "请先停止录制再回放")
            return
        # 切到执行方式 tab，然后开始执行
        self.tab_widget.setCurrentIndex(self.tab_widget.indexOf(self.exec_tab))
        self.start_execution()

    def _on_rec_save(self):
        """把当前步骤保存为新方案"""
        if not self.steps:
            QMessageBox.information(self, "保存", "还没有录制任何步骤")
            return
        # 切到脚本编辑 tab，使用已有的保存功能
        self.tab_widget.setCurrentIndex(self.tab_widget.indexOf(self.steps_tab))
        self.save_as_scheme()

    def _on_rec_clear(self):
        """清空录制"""
        if self.recorder.get_state() != Recorder.STATE_IDLE:
            QMessageBox.warning(self, "清空", "请先停止录制")
            return
        if not self.steps:
            return
        ret = QMessageBox.question(
            self, "清空录制",
            f"确定要清空所有 {len(self.steps)} 个步骤吗？\n此操作不可撤销。",
            QMessageBox.Yes | QMessageBox.No, QMessageBox.No
        )
        if ret == QMessageBox.Yes:
            self.steps = []
            self.update_code_text()
            self.rec_steps_label.setText("步骤：0")

    # —— 辅助方法 ——

    def _refresh_rec_time(self):
        """1s tick 的时长刷新"""
        self.rec_time_label.setText(self._format_duration(self.recorder.get_duration()))

    def _schedule_rec_ui_update(self):
        """合并高频 step_added 事件，100ms debounce 一次 UI 刷新"""
        if self._rec_debounce is None:
            self._rec_debounce = QTimer(self)
            self._rec_debounce.setSingleShot(True)
            self._rec_debounce.setInterval(100)
            self._rec_debounce.timeout.connect(self._do_rec_ui_update)
        if not self._rec_debounce.isActive():
            self._rec_debounce.start()

    def _do_rec_ui_update(self):
        """debounce 到期后执行的真实刷新"""
        self.update_code_text()               # 左侧代码预览区（唯一真实显示）
        self.rec_steps_label.setText(f"步骤：{len(self.steps)}")

    def _format_duration(self, seconds):
        s = int(seconds)
        h, s = divmod(s, 3600)
        m, s = divmod(s, 60)
        return f"时长：{h:02d}:{m:02d}:{s:02d}"

    def _update_recorder_ui_state(self, state):
        """根据 Recorder 状态刷新 tab 里的按钮/标签"""
        if state == Recorder.STATE_RECORDING:
            self.rec_start_btn.setEnabled(False)
            self.rec_pause_btn.setEnabled(True)
            self.rec_pause_btn.setText("暂停")
            self.rec_stop_btn.setEnabled(True)
            self.rec_status_label.setText("状态：录制中")
            self.rec_status_label.setStyleSheet("color: #c0392b;")
        elif state == Recorder.STATE_PAUSED:
            self.rec_pause_btn.setText("继续")
            self.rec_status_label.setText("状态：已暂停")
            self.rec_status_label.setStyleSheet("color: #d35400;")
        else:  # idle
            self.rec_start_btn.setEnabled(True)
            self.rec_pause_btn.setEnabled(False)
            self.rec_pause_btn.setText("暂停")
            self.rec_stop_btn.setEnabled(False)
            self.rec_status_label.setText("状态：空闲")
            self.rec_status_label.setStyleSheet("color: #000000;")
            self.rec_time_label.setText("时长：00:00:00")

    # ============================================
    def closeEvent(self, event):
        """窗口关闭事件处理"""
        # —— 新增：录制中不能直接关 ——
        if hasattr(self, 'recorder') and self.recorder and self.recorder.get_state() != Recorder.STATE_IDLE:
            ret = QMessageBox.question(
                self, "确认退出",
                "正在录制中，确定要退出吗？未保存的录制结果将丢失。",
                QMessageBox.Yes | QMessageBox.No, QMessageBox.No
            )
            if ret == QMessageBox.No:
                event.ignore()
                return
            self.recorder.stop()
            if hasattr(self, '_rec_status_timer') and self._rec_status_timer:
                self._rec_status_timer.stop()

        # 确保在窗口关闭时停止所有线程
        if hasattr(self, 'running') and self.running:
            self.running = False
            # 等待线程结束，设置超时以避免窗口关闭时卡住
            if hasattr(self, 'execution_thread') and self.execution_thread and self.execution_thread.is_alive():
                start_time = time.time()
                while self.execution_thread.is_alive() and time.time() - start_time < 1.0:
                    time.sleep(0.1)
        # 重置线程对象
        if hasattr(self, 'execution_thread'):
            self.execution_thread = None

        # 停止鼠标位置更新定时器
        if hasattr(self, 'mouse_position_timer') and self.mouse_position_timer:
            self.mouse_position_timer.stop()
            self.mouse_position_timer = None

        # 停止全局热键监听器
        self.stop_global_hotkey_listener()
        event.accept()
    
    def start_global_hotkey_listener(self):
        """启动全局热键监听器"""
        # 停止之前的监听器
        self.stop_global_hotkey_listener()
        
        try:
            # 启动新的监听器
            self.hotkey_listener = _pkbd.Listener(
                on_press=self.on_global_key_press,
                on_release=self.on_global_key_release
            )
            self.hotkey_listener.daemon = True
            self.hotkey_listener.start()
        except Exception as e:
            # 捕获可能的异常，避免监听器启动失败导致程序卡死
            self.hotkey_listener = None
    
    def start_mouse_position_timer(self):
        """启动鼠标位置实时更新定时器"""
        # 停止之前的定时器
        if hasattr(self, 'mouse_position_timer') and self.mouse_position_timer:
            self.mouse_position_timer.stop()
        
        # 创建新的定时器，每200毫秒更新一次鼠标位置
        self.mouse_position_timer = QTimer(self)
        self.mouse_position_timer.timeout.connect(self.update_mouse_position)
        self.mouse_position_timer.start(200)  # 200毫秒更新一次，减少UI更新频率
    
    def update_mouse_position(self):
        """实时更新鼠标位置"""
        # 获取当前鼠标位置
        x, y = pyautogui.position()
        # 更新输入框
        self.mouse_x_entry.setText(str(x))
        self.mouse_y_entry.setText(str(y))
    
    def stop_global_hotkey_listener(self):
        """停止全局热键监听器"""
        if hasattr(self, 'hotkey_listener') and self.hotkey_listener:
            try:
                self.hotkey_listener.stop()
                self.hotkey_listener = None
            except Exception:
                pass
    
    def _get_key_name(self, key):
        """获取键的名称"""
        key_str = str(key).replace("'", "").lower()
        if key_str == 'key.ctrl_l' or key_str == 'key.ctrl_r':
            return 'ctrl'
        elif key_str == 'key.alt_l' or key_str == 'key.alt_r':
            return 'alt'
        elif key_str == 'key.shift_l' or key_str == 'key.shift_r':
            return 'shift'
        elif key_str == 'key.cmd' or key_str == 'key.cmd_r':
            return 'win'
        else:
            # 处理普通按键
            if len(key_str) == 1:
                return key_str
            else:
                # 处理特殊按键
                special_keys = {
                    'key.space': 'space',
                    'key.enter': 'enter',
                    'key.tab': 'tab',
                    'key.backspace': 'backspace',
                    'key.delete': 'delete',
                    'key.up': 'up',
                    'key.down': 'down',
                    'key.left': 'left',
                    'key.right': 'right',
                    'key.home': 'home',
                    'key.end': 'end',
                    'key.page_up': 'page up',
                    'key.page_down': 'page down',
                    'key.esc': 'escape',
                    'key.pause': 'pause',
                    'key.caps_lock': 'caps lock',
                    'key.num_lock': 'num lock',
                    'key.scroll_lock': 'scroll lock',
                    'key.print_screen': 'print screen',
                    'key.insert': 'insert',
                    'key.menu': 'menu',
                    'key.num_0': '0',
                    'key.num_1': '1',
                    'key.num_2': '2',
                    'key.num_3': '3',
                    'key.num_4': '4',
                    'key.num_5': '5',
                    'key.num_6': '6',
                    'key.num_7': '7',
                    'key.num_8': '8',
                    'key.num_9': '9',
                    'key.num_add': 'num add',
                    'key.num_subtract': 'num subtract',
                    'key.num_multiply': 'num multiply',
                    'key.num_divide': 'num divide',
                    'key.num_decimal': 'num decimal',
                    'key.num_enter': 'num enter'
                }
                
                # 处理功能键（F1-F24）
                if key_str.startswith('key.f'):
                    # 提取功能键编号
                    f_number = key_str[5:]
                    if f_number.isdigit():
                        return f'f{f_number}'
                
                return special_keys.get(key_str, None)
    
    def on_global_key_press(self, key):
        """处理全局键盘按键按下事件"""
        key_name = self._get_key_name(key)
        if key_name:
            self.currently_pressed_keys.add(key_name)
            
            # —— 录制功能全局快捷键（Ctrl+Alt+F9/F10/F11，避开 Alt+字母的系统拦截）——
            combo = self.currently_pressed_keys
            if 'ctrl' in combo and 'alt' in combo:
                # 内联 Event 类（和 Recorder._post_event 保持一致）
                def _mk_event(etype, **kw):
                    class _Ev(QEvent):
                        def __init__(self, e, **kwargs):
                            super().__init__(QEvent.Type(QEvent.User + 200))
                            self.etype = e
                            self.kwargs = kwargs
                    return _Ev(etype, **kw)
                if 'f9' in combo and self.recorder.get_state() == self.recorder.STATE_IDLE:
                    QCoreApplication.postEvent(self, _mk_event('recorder_action', action='start'))
                    return
                elif 'f10' in combo and self.recorder.get_state() in (self.recorder.STATE_RECORDING, self.recorder.STATE_PAUSED):
                    QCoreApplication.postEvent(self, _mk_event('recorder_action', action='toggle_pause'))
                    return
                elif 'f11' in combo and self.recorder.get_state() != self.recorder.STATE_IDLE:
                    QCoreApplication.postEvent(self, _mk_event('recorder_action', action='stop'))
                    return
            
            # 检查是否是Ctrl+Space组合键，并且有热键输入框获得了焦点
            if 'ctrl' in self.currently_pressed_keys and 'space' in self.currently_pressed_keys:
                # 使用QCoreApplication.postEvent确保在主线程中更新UI
                class CtrlSpaceEvent(QEvent):
                    def __init__(self):
                        super().__init__(QEvent.User)
                QCoreApplication.postEvent(self, CtrlSpaceEvent())

    def on_global_key_release(self, key):
        """处理全局键盘按键释放事件"""
        # 获取当前释放的键
        key_name = self._get_key_name(key)
        if key_name:
            # 录制过程中跳过执行热键（防止误触 F10/Pause 触发回放）
            recording = self.recorder.get_state() != self.recorder.STATE_IDLE
            
            # 检查是否按下了热键
            hotkey_text = self.start_btn_entry.text().strip()
            if hotkey_text and not recording:
                # 解析热键
                expected_keys = set([k.strip().lower() for k in hotkey_text.split('+')])
                
                # 检查是否匹配热键（包含当前释放的键）
                current_keys_with_released = self.currently_pressed_keys.copy()
                current_keys_with_released.add(key_name)
                
                if expected_keys == current_keys_with_released:
                    # 切换执行状态 - 使用QCoreApplication.postEvent确保在主线程中执行
                    logger.info(f"⌨ 热键触发：expected={expected_keys} match current={current_keys_with_released} → postEvent HotkeyEvent")
                    # 创建一个自定义事件
                    class HotkeyEvent(QEvent):
                        def __init__(self):
                            super().__init__(QEvent.User)
                    # 发送事件到主线程
                    QCoreApplication.postEvent(self, HotkeyEvent())
            
            # 检查是否按下了获取鼠标位置的快捷键，并且获取鼠标位置快捷键输入框没有焦点
            get_pos_hotkey = self.get_pos_hotkey_entry.text().strip().lower()
            if get_pos_hotkey and key_name == get_pos_hotkey and not self.get_pos_hotkey_entry.hasFocus():
                # 触发获取鼠标位置 - 使用QCoreApplication.postEvent确保在主线程中执行
                # 直接使用User事件类型，通过事件对象的属性来区分
                event = QEvent(QEvent.User)
                event.get_pos_event = True
                # 发送事件到主线程
                QCoreApplication.postEvent(self, event)
            
            # 检查是否按下了下一行的快捷键，并且下一行快捷键输入框没有焦点
            next_line_hotkey = self.next_line_entry.text().strip().lower()
            if next_line_hotkey and key_name == next_line_hotkey and not self.next_line_entry.hasFocus():
                # 触发执行下一行 - 使用QCoreApplication.postEvent确保在主线程中执行
                event = QEvent(QEvent.User)
                event.next_line_event = True
                # 发送事件到主线程
                QCoreApplication.postEvent(self, event)
            
            # 从集合中移除释放的键
            if key_name in self.currently_pressed_keys:
                self.currently_pressed_keys.remove(key_name)
    
    def on_code_text_click(self, event):
        """处理代码文本框的鼠标点击事件，实现单击选中整行。
        仅左键强制选整行；右键保留 Qt 原生行为（拖选 + 右键菜单）。"""
        # 先让 Qt 处理鼠标事件（包括右键拖选）
        QTextEdit.mousePressEvent(self.code_text, event)

        # 只在左键时强制选整行 — 右键不覆盖，保留拖选/光标位置供 context menu 用
        if event.button() == Qt.LeftButton:
            cursor = self.code_text.cursorForPosition(event.pos())
            cursor.movePosition(cursor.StartOfLine)
            cursor.movePosition(cursor.EndOfLine, cursor.KeepAnchor)
            self.code_text.setTextCursor(cursor)

    def update_scheme_list(self) -> None:
        """更新方案列表"""
        # 记录当前选中的方案
        current_scheme = self.scheme_combobox.currentText()
        
        schemes: List[str] = []
        if os.path.exists(self.schemes_dir):
            for file in os.listdir(self.schemes_dir):
                if file.endswith('.json') and file != 'locked_schemes.json':
                    scheme_name = file[:-5]  # 移除.json后缀
                    schemes.append(scheme_name)
        
        # 更新方案选择框
        self.scheme_combobox.clear()
        for i, scheme_name in enumerate(schemes):
            self.scheme_combobox.addItem(scheme_name)
            # 检查方案是否被锁定
            if scheme_name in self.locked_schemes:
                # 为锁定的方案设置红色字体
                self.scheme_combobox.setItemData(i, QColor('red'), Qt.ForegroundRole)
        
        # 更新脚本选择框
        self.script_combobox.clear()
        for i, scheme_name in enumerate(schemes):
            self.script_combobox.addItem(scheme_name)
            # 检查方案是否被锁定
            if scheme_name in self.locked_schemes:
                # 为锁定的方案设置红色字体
                self.script_combobox.setItemData(i, QColor('red'), Qt.ForegroundRole)
        
        # 选择方案（如果有的话）
        if schemes:
            # 尝试重新选择原来的方案
            scheme_index = self.scheme_combobox.findText(current_scheme)
            if scheme_index >= 0:
                self.scheme_combobox.setCurrentIndex(scheme_index)
                self.script_combobox.setCurrentIndex(scheme_index)
            else:
                # 如果原来的方案不存在，则选择第一个
                self.scheme_combobox.setCurrentIndex(0)
                self.script_combobox.setCurrentIndex(0)
            
            # 检查当前选中的方案是否被锁定，如果是则更新显示样式
            current_scheme = self.scheme_combobox.currentText()
            if current_scheme in self.locked_schemes:
                # 为当前选中的锁定方案设置红色字体
                self.scheme_combobox.setStyleSheet(f"QComboBox {{ color: red; }}")
                self.script_combobox.setStyleSheet(f"QComboBox {{ color: red; }}")
            else:
                # 恢复默认样式
                self.scheme_combobox.setStyleSheet("")
                self.script_combobox.setStyleSheet("")
    
    def update_screenshot_list(self) -> None:
        """更新截图下拉菜单列表"""
        # 清空下拉框
        self.screenshot_combobox.clear()
        
        # 获取所有截图文件
        screenshot_files = []
        if os.path.exists(self.screenshots_dir):
            screenshot_files = [f for f in os.listdir(self.screenshots_dir) if f.endswith(('.png', '.jpg', '.jpeg', '.bmp', '.gif'))]
            for screenshot_file in screenshot_files:
                self.screenshot_combobox.addItem(screenshot_file)
        
        # 根据下拉菜单是否为空，启用或禁用"加入"按钮
        if not screenshot_files:
            self.screenshot_add_btn.setEnabled(False)
        else:
            self.screenshot_add_btn.setEnabled(True)
    
    def add_screenshot(self) -> None:
        """添加加载截图操作步骤"""
        # 获取选中的截图文件名
        screenshot_filename = self.screenshot_combobox.currentText()
        if not screenshot_filename:
            QMessageBox.warning(self, "警告", "请先选择一张截图")
            return
        
        # 创建加载截图的操作步骤
        step = {
            "type": "screenshot",
            "filename": screenshot_filename,
            "code": f"# 加载截图: {screenshot_filename}\nself.load_and_match_screenshot('{screenshot_filename}')"
        }
        self.add_step_with_insert_mode(step)
    
    def capture_screenshot(self) -> None:
        """执行截图功能，实现鼠标选择截图区域"""
        logger.info("=== 开始截图 ===")
        try:
            import datetime

            # —— PySide2 框选窗口（替代原 tkinter 方案）——
            from PySide2.QtWidgets import QWidget
            from PySide2.QtCore import Qt, QPoint, QRect, QEventLoop
            from PySide2.QtGui import QPainter, QColor, QPen, QBrush, QGuiApplication

            class RegionSelector(QWidget):
                """全屏半透明遮罩 + 红框框选器（从 _test_pyside2_screenshot.py 迁移）"""

                def __init__(self):
                    super().__init__(None,
                                     Qt.FramelessWindowHint |
                                     Qt.WindowStaysOnTopHint |
                                     Qt.Tool)
                    self.setAttribute(Qt.WA_TranslucentBackground, True)
                    self.setAttribute(Qt.WA_NoSystemBackground, True)
                    screen_rect = QGuiApplication.primaryScreen().virtualGeometry()
                    self.setGeometry(screen_rect)
                    self.setCursor(Qt.CrossCursor)
                    self._start_pos = None
                    self._end_pos = None
                    self._dragging = False
                    self._cancelled = False
                    self._result = None
                    self._loop = None

                def get_region(self):
                    self.showFullScreen()
                    self.activateWindow()
                    self.setFocus()
                    self._loop = QEventLoop()
                    self._loop.exec_()
                    if self._cancelled or self._result is None:
                        return None
                    return self._result

                def _quit_loop(self):
                    if self._loop is not None:
                        self._loop.quit()
                        self._loop = None
                    self.close()

                def mousePressEvent(self, event):
                    if event.button() == Qt.LeftButton:
                        self._start_pos = event.pos()
                        self._end_pos = event.pos()
                        self._dragging = True
                        self.update()
                    elif event.button() == Qt.RightButton:
                        self._cancelled = True
                        self._quit_loop()

                def mouseMoveEvent(self, event):
                    if self._dragging:
                        self._end_pos = event.pos()
                        self.update()

                def mouseReleaseEvent(self, event):
                    if event.button() == Qt.LeftButton and self._dragging:
                        self._end_pos = event.pos()
                        self._dragging = False
                        self.update()
                        rect = self._normalized_rect(self._start_pos, self._end_pos)
                        if rect.width() > 2 and rect.height() > 2:
                            top_left_global = self.mapToGlobal(rect.topLeft())
                            self._result = (
                                top_left_global.x(),
                                top_left_global.y(),
                                rect.width(),
                                rect.height(),
                            )
                        self._quit_loop()

                def keyPressEvent(self, event):
                    if event.key() == Qt.Key_Escape:
                        self._cancelled = True
                        self._quit_loop()

                def paintEvent(self, event):
                    painter = QPainter(self)
                    painter.setRenderHint(QPainter.Antialiasing)
                    painter.fillRect(self.rect(), QColor(255, 255, 255, 77))
                    if self._start_pos is not None and self._end_pos is not None:
                        rect = self._normalized_rect(self._start_pos, self._end_pos)
                        painter.fillRect(rect, QBrush(QColor(0, 100, 255, 80), Qt.Dense4Pattern))
                        pen = QPen(QColor(255, 0, 0), 2, Qt.SolidLine)
                        painter.setPen(pen)
                        painter.drawRect(rect)
                    painter.end()

                @staticmethod
                def _normalized_rect(p1, p2):
                    x1 = min(p1.x(), p2.x())
                    y1 = min(p1.y(), p2.y())
                    x2 = max(p1.x(), p2.x())
                    y2 = max(p1.y(), p2.y())
                    return QRect(x1, y1, x2 - x1, y2 - y1)

            # 执行框选
            selector = RegionSelector()
            region = selector.get_region()
            
            # 检查是否取消了截图
            if region is None:
                logger.info("用户取消了截图操作")
                return
            
            x, y, width, height = region
            logger.info(f"截图区域: x={x}, y={y}, width={width}, height={height}")
            
            # 确保框选的区域有效
            if width > 10 and height > 10:
                # 生成默认截图文件名
                timestamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
                default_filename = f"screenshot_{timestamp}.png"
                
                # 弹出文件名输入对话框
                screenshot_filename, ok = QInputDialog.getText(self, "保存截图", "请输入文件名:", QLineEdit.Normal, default_filename)
                
                if ok and screenshot_filename:
                    # 确保文件名以.png结尾
                    if not screenshot_filename.endswith('.png'):
                        screenshot_filename += '.png'
                    
                    # 构建截图路径（固定路径）
                    screenshot_path = os.path.join(self.screenshots_dir, screenshot_filename)
                    logger.info(f"截图保存路径: {screenshot_path}")
                    
                    # 截取框选区域
                    selected_screenshot = pyautogui.screenshot(region=(x, y, width, height))
                    selected_screenshot.save(screenshot_path)
                    logger.info(f"截图已保存，文件大小: {os.path.getsize(screenshot_path)} 字节")
                    
                    # 更新截图列表
                    self.update_screenshot_list()
                    
                    # 选择新截图
                    index = self.screenshot_combobox.findText(screenshot_filename)
                    if index != -1:
                        self.screenshot_combobox.setCurrentIndex(index)
                    
                    logger.info(f"✓ 截图成功: {screenshot_filename}")
                    QMessageBox.information(self, "成功", f"截图已保存: {screenshot_filename}")
                else:
                    logger.info("用户取消了文件名输入")
            else:
                logger.warning(f"框选区域过小: width={width}, height={height}")
                QMessageBox.warning(self, "警告", "框选区域过小，请重新框选")
        except Exception as e:
            logger.error(f"截图失败: {str(e)}", exc_info=True)
            QMessageBox.critical(self, "错误", f"截图失败: {str(e)}")
        
        logger.info("=== 截图完成 ===\n")
    
    def load_and_match_screenshot(self, filename: str) -> None:
        """加载并匹配截图"""
        logger.info(f"=== 开始加载截图 ===")
        logger.info(f"截图文件名: {filename}")
        
        try:
            # 使用get_resource_path确保路径正确（支持打包环境）
            screenshots_abs_dir = get_resource_path("screenshots")
            logger.info(f"截图目录路径: {screenshots_abs_dir}")
            
            if not os.path.exists(screenshots_abs_dir):
                logger.error(f"截图目录不存在: {screenshots_abs_dir}")
                print(f"截图目录不存在: {screenshots_abs_dir}")
                return
            
            # 尝试处理编码问题
            matched_file = None
            try:
                # 获取screenshots目录下的所有文件
                files = os.listdir(screenshots_abs_dir)
                logger.info(f"截图目录文件列表: {files}")
                
                if not files:
                    logger.warning(f"截图目录为空: {screenshots_abs_dir}")
                    print(f"截图目录为空: {screenshots_abs_dir}")
                    return
                
                # 遍历文件，寻找可能的匹配
                for file in files:
                    # 尝试多种编码匹配方式
                    try:
                        # 方式1: 直接比较
                        if file == filename:
                            matched_file = file
                            logger.info(f"匹配成功: {file} == {filename}")
                            break
                        # 方式2: 使用GBK编码
                        if file.encode('gbk', 'ignore').decode('gbk', 'ignore') == filename:
                            matched_file = file
                            logger.info(f"匹配成功 (GBK): {file} == {filename}")
                            break
                        # 方式3: 使用UTF-8编码
                        if file.encode('utf-8', 'ignore').decode('utf-8', 'ignore') == filename:
                            matched_file = file
                            logger.info(f"匹配成功 (UTF-8): {file} == {filename}")
                            break
                    except Exception:
                        pass
            except Exception as encode_error:
                logger.error(f"处理编码问题时出错: {str(encode_error)}")
                print(f"处理编码问题时出错: {str(encode_error)}")
            
            # 如果找到匹配的文件，使用它
            if matched_file:
                screenshot_path = os.path.join(screenshots_abs_dir, matched_file)
                logger.info(f"使用匹配文件: {matched_file}")
            else:
                # 否则使用原始文件名
                screenshot_path = os.path.join(screenshots_abs_dir, filename)
                logger.warning(f"未找到匹配文件，使用原始文件名: {filename}")
            
            # 检查截图文件是否存在
            if not os.path.exists(screenshot_path):
                logger.error(f"截图文件不存在: {screenshot_path}")
                print(f"截图文件不存在: {screenshot_path}")
                return
            
            logger.info(f"截图文件存在，路径: {screenshot_path}")
            logger.info(f"截图文件大小: {os.path.getsize(screenshot_path)} 字节")
            
            # 尝试匹配截图
            logger.info(f"开始匹配截图...")
            
            # 尝试使用临时文件的方式来处理中文路径问题
            temp_file_path = None
            try:
                # 创建临时文件在系统临时目录（不包含中文路径）
                with tempfile.NamedTemporaryFile(suffix='.png', delete=False) as temp_file:
                    temp_file_path = temp_file.name
                
                logger.info(f"创建临时文件: {temp_file_path}")
                
                # 使用PIL库来读取图像并保存到临时文件，避免中文路径问题
                img = Image.open(screenshot_path)
                img.save(temp_file_path)
                logger.info(f"成功保存图像到临时文件")
                
                # 使用临时文件进行匹配
                location = pyautogui.locateOnScreen(temp_file_path)
                
                if location:
                    # 计算截图中心位置
                    center_x, center_y = pyautogui.center(location)
                    logger.info(f"✓ 找到截图，中心位置: ({center_x}, {center_y})")
                    print(f"找到截图，中心位置: ({center_x}, {center_y})")
                    
                    # 移动鼠标到截图中心，使用平滑移动
                    pyautogui.moveTo(center_x, center_y, duration=0.2)
                    logger.info(f"✓ 鼠标已移动到截图中心: ({center_x}, {center_y})")
                    print(f"鼠标已移动到截图中心: ({center_x}, {center_y})")
                else:
                    logger.warning(f"✗ 未找到截图: {filename}")
                    print(f"未找到截图: {filename}")
            except Exception as e:
                logger.error(f"使用临时文件处理时出错: {str(e)}", exc_info=True)
                print(f"使用临时文件处理时出错: {str(e)}")
                # 尝试直接使用路径
                try:
                    location = pyautogui.locateOnScreen(screenshot_path)
                    if location:
                        # 计算截图中心位置
                        center_x, center_y = pyautogui.center(location)
                        logger.info(f"✓ 找到截图（直接路径），中心位置: ({center_x}, {center_y})")
                        print(f"找到截图，中心位置: ({center_x}, {center_y})")
                        
                        # 移动鼠标到截图中心，使用平滑移动
                        pyautogui.moveTo(center_x, center_y, duration=0.2)
                        logger.info(f"✓ 鼠标已移动到截图中心（直接路径）: ({center_x}, {center_y})")
                        print(f"鼠标已移动到截图中心: ({center_x}, {center_y})")
                    else:
                        logger.warning(f"✗ 未找到截图（直接路径）: {filename}")
                        print(f"未找到截图: {filename}")
                except Exception as e2:
                    logger.error(f"直接使用路径处理时出错: {str(e2)}", exc_info=True)
                    print(f"直接使用路径处理时出错: {str(e2)}")
            finally:
                # 清理临时文件
                try:
                    if temp_file_path and os.path.exists(temp_file_path):
                        os.unlink(temp_file_path)
                        logger.info(f"清理临时文件: {temp_file_path}")
                        print(f"清理临时文件: {temp_file_path}")
                except Exception as e:
                    logger.error(f"清理临时文件时出错: {str(e)}")
        except Exception as e:
            logger.error(f"匹配截图时出错: {str(e)}", exc_info=True)
            print(f"匹配截图时出错: {str(e)}")
        
        logger.info(f"=== 截图加载完成 ===\n")
    
    def save_scheme(self) -> None:
        """保存方案"""
        scheme_name = self.scheme_combobox.currentText()
        if not scheme_name:
            scheme_name, ok = QInputDialog.getText(self, "保存方案", "请输入方案名称：")
            if not ok or not scheme_name:
                return
        
        # 检查方案是否被锁定
        if scheme_name in self.locked_schemes:
            self.show_message("错误", f"方案 '{scheme_name}' 已被锁定，无法保存")
            return
        
        scheme_data: Dict[str, Any] = {
            'steps': self.steps,
            'hotkey': self.start_btn_entry.text(),
            'get_pos_hotkey': self.get_pos_hotkey_entry.text(),
            'exec_mode': self.exec_mode_var,
            'interval': self.interval_entry.text(),
            'count': self.count_entry.text(),
            'step_settings': {
                'enabled': self.step_enable_check.isChecked() if hasattr(self, 'step_enable_check') else False,
                'direction': self.step_direction_combobox.currentText() if hasattr(self, 'step_direction_combobox') else 'y坐标',
                'value': self.step_value_entry.text() if hasattr(self, 'step_value_entry') else '40'
            },
            'template_settings': {
                'current_template': self.template_input.text(),
                'preset_templates': [self.preset_template_combobox.itemText(i) for i in range(self.preset_template_combobox.count())],
                'selected_preset_index': self.preset_template_combobox.currentIndex()
            }
        }
        
        try:
            # 确保方案目录存在
            if not os.path.exists(self.schemes_dir):
                os.makedirs(self.schemes_dir)
            
            scheme_path = os.path.join(self.schemes_dir, f"{scheme_name}.json")
            with open(scheme_path, 'w', encoding='utf-8') as f:
                json.dump(scheme_data, f, ensure_ascii=False, indent=2)
            
            self.show_message("成功", f"方案 '{scheme_name}' 保存成功")
            self.update_scheme_list()
        except Exception as e:
            self.show_message("错误", f"保存方案失败: {str(e)}")
    
    def save_as_scheme(self) -> None:
        """另存为方案"""
        # 无论当前是否有选中的方案，都弹出对话框让用户输入新的方案名称
        scheme_name, ok = QInputDialog.getText(self, "另存为方案", "请输入新的方案名称：")
        if not ok or not scheme_name:
            return
        
        scheme_data: Dict[str, Any] = {
            'steps': self.steps,
            'hotkey': self.start_btn_entry.text(),
            'get_pos_hotkey': self.get_pos_hotkey_entry.text(),
            'exec_mode': self.exec_mode_var,
            'interval': self.interval_entry.text(),
            'count': self.count_entry.text(),
            'step_settings': {
                'enabled': self.step_enable_check.isChecked() if hasattr(self, 'step_enable_check') else False,
                'direction': self.step_direction_combobox.currentText() if hasattr(self, 'step_direction_combobox') else 'y坐标',
                'value': self.step_value_entry.text() if hasattr(self, 'step_value_entry') else '40'
            },
            'template_settings': {
                'current_template': self.template_input.text(),
                'preset_templates': [self.preset_template_combobox.itemText(i) for i in range(self.preset_template_combobox.count())],
                'selected_preset_index': self.preset_template_combobox.currentIndex()
            }
        }
        
        try:
            # 确保方案目录存在
            if not os.path.exists(self.schemes_dir):
                os.makedirs(self.schemes_dir)
            
            scheme_path = os.path.join(self.schemes_dir, f"{scheme_name}.json")
            with open(scheme_path, 'w', encoding='utf-8') as f:
                json.dump(scheme_data, f, ensure_ascii=False, indent=2)
            
            self.show_message("成功", f"方案 '{scheme_name}' 另存成功")
            self.update_scheme_list()
        except Exception as e:
            self.show_message("错误", f"另存方案失败: {str(e)}")
    
    def _open_script_folder(self) -> None:
        """打开脚本（schemes）所在的文件夹"""
        folder = self.schemes_dir
        if not os.path.exists(folder):
            # schemes 目录不存在，打开 base_dir
            folder = self.base_dir
            if not os.path.exists(folder):
                QMessageBox.warning(self, "打开文件夹", "脚本文件夹不存在")
                return
        # QDesktopServices 支持路径中有空格和中文
        QDesktopServices.openUrl(QUrl.fromLocalFile(folder))
    
    def use_scheme(self) -> None:
        """使用方案"""
        # 优先使用脚本选择框中的方案，如果为空则使用方案选择框
        scheme_name = self.script_combobox.currentText() or self.scheme_combobox.currentText()
        if not scheme_name:
            self._flash_status("✗ 请选择方案", kind='error', duration=3000)
            return
        
        scheme_path = os.path.join(self.schemes_dir, f"{scheme_name}.json")
        if not os.path.exists(scheme_path):
            self._flash_status(f"✗ 方案 '{scheme_name}' 不存在", kind='error', duration=3000)
            return
        
        try:
            with open(scheme_path, 'r', encoding='utf-8') as f:
                scheme_data: Dict[str, Any] = json.load(f)
            
            # 验证方案数据格式
            if not isinstance(scheme_data, dict):
                QMessageBox.critical(self, "错误", "方案文件格式错误")
                return
            
            self.steps = scheme_data.get('steps', [])
            self.start_btn_entry.setText(scheme_data.get('hotkey', "F10"))
            self.exec_mode_var = scheme_data.get('exec_mode', "count")
            if self.exec_mode_var == "interval":
                self.interval_radio.setChecked(True)
            elif self.exec_mode_var == "line_by_line":
                self.line_by_line_radio.setChecked(True)
            else:
                self.count_radio.setChecked(True)
            self.interval_entry.setText(scheme_data.get('interval', "2000"))
            self.count_entry.setText(scheme_data.get('count', "1"))
            
            # 加载步长设置
            step_settings = scheme_data.get('step_settings', {})
            if hasattr(self, 'step_enable_check'):
                self.step_enable_check.setChecked(step_settings.get('enabled', False))
            if hasattr(self, 'step_direction_combobox'):
                self.step_direction_combobox.setCurrentText(step_settings.get('direction', 'y坐标'))
            if hasattr(self, 'step_value_entry'):
                self.step_value_entry.setText(step_settings.get('value', '40'))
            
            # 加载获取鼠标位置快捷键
            if hasattr(self, 'get_pos_hotkey_entry'):
                self.get_pos_hotkey_entry.setText(scheme_data.get('get_pos_hotkey', 'Pause'))
            
            # 加载模板设置
            template_settings = scheme_data.get('template_settings', {})
            if hasattr(self, 'template_input'):
                self.template_input.setText(template_settings.get('current_template', '{1}_{2}_{3}'))
            if hasattr(self, 'preset_template_combobox'):
                preset_templates = template_settings.get('preset_templates', [
                    "{1}_{2}_{3}",
                    "{1}_{2}",
                    "{2}_{1}",
                    "{1}_111_{2}",
                    "{1}-{2}-{3}",
                    "{1},{2},{3}",
                    "[{1}]{2}({3})"
                ])
                self.preset_template_combobox.clear()
                self.preset_template_combobox.addItems(preset_templates)
                selected_index = template_settings.get('selected_preset_index', 0)
                if 0 <= selected_index < self.preset_template_combobox.count():
                    self.preset_template_combobox.setCurrentIndex(selected_index)
            
            self.update_code_text()
            self._flash_status(f"✓ 方案 '{scheme_name}' 加载成功", kind='success', duration=2500)
        except json.JSONDecodeError:
            self._flash_status("✗ 方案文件格式错误，无法解析", kind='error', duration=3000)
        except Exception as e:
            self._flash_status(f"✗ 加载方案失败: {str(e)}", kind='error', duration=3000)
    
    def delete_scheme(self) -> None:
        """删除方案"""
        scheme_name = self.scheme_combobox.currentText()
        if not scheme_name:
            QMessageBox.critical(self, "错误", "请选择方案")
            return
        
        # 检查方案是否被锁定
        if scheme_name in self.locked_schemes:
            self.show_message("错误", f"方案 '{scheme_name}' 已被锁定，无法删除")
            return
        
        scheme_path = os.path.join(self.schemes_dir, f"{scheme_name}.json")
        if not os.path.exists(scheme_path):
            QMessageBox.critical(self, "错误", f"方案 '{scheme_name}' 不存在")
            return
        
        reply = QMessageBox.question(self, "确认", f"确定要删除方案 '{scheme_name}' 吗？",
                                    QMessageBox.Yes | QMessageBox.No, QMessageBox.No)
        
        if reply == QMessageBox.Yes:
            try:
                os.remove(scheme_path)
                QMessageBox.information(self, "成功", f"方案 '{scheme_name}' 删除成功")
                self.update_scheme_list()
            except Exception as e:
                QMessageBox.critical(self, "错误", f"删除方案失败: {str(e)}")
    
    def get_mouse_position(self) -> None:
        """获取鼠标位置并添加到左侧列表"""
        # 获取当前输入框中的鼠标位置（已经由update_mouse_position实时更新）
        try:
            x = int(self.mouse_x_entry.text())
            y = int(self.mouse_y_entry.text())
        except ValueError:
            # 如果输入框中的值无效，使用当前实际鼠标位置
            x, y = pyautogui.position()
        
        # 检查复选框的状态
        click = False
        click_type = "单击"
        if hasattr(self, 'mouse_click_single') and hasattr(self, 'mouse_click_double'):
            click = self.mouse_click_single.isChecked() or self.mouse_click_double.isChecked()
            click_type = "双击" if self.mouse_click_double.isChecked() else "单击"
        
        # 创建鼠标移动步骤
        step = {
            'type': 'mouse_move',
            'x': x,
            'y': y,
            'click': click,
            'click_type': click_type
        }
        
        # 检查步长设置是否启用
        if hasattr(self, 'step_enable_check') and self.step_enable_check.isChecked():
            step['use_step'] = True
            step['step_direction'] = self.step_direction_combobox.currentText() if hasattr(self, 'step_direction_combobox') else 'y坐标'
            step['step_value'] = self.step_value_entry.text() if hasattr(self, 'step_value_entry') else '40'
        
        # 使用add_step_with_insert_mode方法添加步骤，这样会触发自动添加等待时间的逻辑
        self.add_step_with_insert_mode(step)
        
        # 确保鼠标位置实时更新继续运行
        # 不需要停止定时器，因为我们希望添加完成后输入框继续随鼠标移动更新
    
    def clear_mouse_move(self) -> None:
        """清空鼠标移动输入"""
        self.mouse_x_entry.clear()
        self.mouse_y_entry.clear()
    
    def clear_key(self) -> None:
        """清空键盘按键输入"""
        self.key_entry.clear()
    
    def clear_wait(self) -> None:
        """清空等待时间输入"""
        self.wait_entry.setText("200")
    
    def clear_hotkey(self) -> None:
        """清空组合按键输入"""
        self.hotkey_entry.clear()
    
    def clear_hotkey_content(self) -> None:
        """在左侧代码区域添加清除内容的操作步骤"""
        # 添加组合键ctrl+a
        step1 = {
            "type": "hotkey",
            "keys": ["ctrl", "a"],
            "code": "pyautogui.hotkey('ctrl', 'a')"
        }
        self.steps.append(step1)
        
        # 添加等待时间100毫秒
        step2 = {
            "type": "wait",
            "time": 100,
            "code": f"time.sleep({100/1000})",
            "auto": False
        }
        self.steps.append(step2)
        
        # 添加键盘按键backspace
        step3 = {
            "type": "key_press",
            "key": "backspace",
            "key_type": "单击",
            "code": "pyautogui.press('backspace')"
        }
        self.steps.append(step3)
        
        # 添加等待时间100毫秒
        step4 = {
            "type": "wait",
            "time": 100,
            "code": f"time.sleep({100/1000})",
            "auto": False
        }
        self.steps.append(step4)
        
        # 更新代码显示
        self.update_code_text()
    
    def clear_text(self) -> None:
        """清空文本输入"""
        self.text_entry.clear()
    
    def toggle_insert_mode(self) -> None:
        """切换插入模式"""
        self.insert_mode = not self.insert_mode
        if self.insert_mode:
            self.insert_mode_btn.setStyleSheet("background-color: #4CAF50; color: white;")
        else:
            self.insert_mode_btn.setStyleSheet("")
    
    def add_mouse_move(self) -> None:
        """添加鼠标移动步骤"""
        try:
            x_text = self.mouse_x_entry.text().strip()
            y_text = self.mouse_y_entry.text().strip()
            
            if not x_text or not y_text:
                QMessageBox.critical(self, "错误", "请输入完整的坐标值")
                return
            
            try:
                x = int(x_text)
                y = int(y_text)
            except ValueError as e:
                QMessageBox.critical(self, "错误", f"坐标值必须为整数: {str(e)}")
                return
            
            # 验证坐标值的合理性
            if x < 0 or y < 0:
                QMessageBox.critical(self, "错误", "坐标值不能为负数")
                return
            
            # 验证坐标值的范围（假设屏幕最大分辨率为4096x4096）
            if x > 4096 or y > 4096:
                QMessageBox.critical(self, "错误", "坐标值超出合理范围")
                return
            
            # 确定点击类型
            click = self.mouse_click_single.isChecked() or self.mouse_click_double.isChecked()
            click_type = "双击" if self.mouse_click_double.isChecked() else "单击"
            
            step: Dict[str, Any] = {
                'type': 'mouse_move',
                'x': x,
                'y': y,
                'click': click,
                'click_type': click_type
            }
            
            # 检查步长设置是否启用
            if hasattr(self, 'step_enable_check') and self.step_enable_check.isChecked():
                step['use_step'] = True
                step['step_direction'] = self.step_direction_combobox.currentText() if hasattr(self, 'step_direction_combobox') else 'y坐标'
                step['step_value'] = self.step_value_entry.text() if hasattr(self, 'step_value_entry') else '40'
            
            self.add_step_with_insert_mode(step)
        except Exception as e:
            QMessageBox.critical(self, "错误", f"添加鼠标移动步骤失败: {str(e)}")
    
    def add_mouse_click(self) -> None:
        """添加鼠标点击步骤"""
        button_map = {
            "左键": "left",
            "右键": "right",
            "中键": "middle"
        }
        
        button = button_map.get(self.mouse_button_combobox.currentText(), "left")
        click_type = self.mouse_click_type_combobox.currentText()
        
        step: Dict[str, Any] = {
            'type': 'mouse_click',
            'button': button,
            'click_type': click_type
        }
        
        # 如果是"按下放开"类型，添加方向和像素信息
        if click_type == "按下放开":
            direction = self.mouse_drag_direction_combobox.currentText()
            try:
                pixels = int(self.mouse_drag_pixels_entry.text())
            except ValueError:
                QMessageBox.critical(self, "错误", "像素值必须为整数")
                return
            
            step['drag_direction'] = direction
            step['drag_pixels'] = pixels
        
        self.add_step_with_insert_mode(step)
    
    def add_key_press(self) -> None:
        """添加键盘按键步骤"""
        key = self.key_entry.text().strip()
        if not key:
            QMessageBox.critical(self, "错误", "请输入按键")
            return
        
        key_type = self.key_type_combobox.currentText()
        
        step: Dict[str, Any] = {
            'type': 'key_press',
            'key': key,
            'key_type': key_type
        }
        
        self.add_step_with_insert_mode(step)
    
    def add_wait(self) -> None:
        """添加等待步骤"""
        try:
            wait_text = self.wait_entry.text().strip()
            
            if not wait_text:
                QMessageBox.critical(self, "错误", "请输入等待时间")
                return
            
            try:
                wait_time = int(wait_text)
            except ValueError as e:
                QMessageBox.critical(self, "错误", f"等待时间必须为整数: {str(e)}")
                return
            
            # 验证等待时间的合理性
            if wait_time < 0:
                QMessageBox.critical(self, "错误", "等待时间不能为负数")
                return
            
            # 验证等待时间的范围（假设最大等待时间为3600000ms = 1小时）
            if wait_time > 3600000:
                QMessageBox.critical(self, "错误", "等待时间不能超过1小时")
                return
            
            step: Dict[str, Any] = {
                'type': 'wait',
                'time': wait_time
            }
            
            self.add_step_with_insert_mode(step)
        except Exception as e:
            QMessageBox.critical(self, "错误", f"添加等待步骤失败: {str(e)}")
    
    def add_hotkey(self) -> None:
        """添加组合按键步骤"""
        hotkey = self.hotkey_entry.text().strip()
        if not hotkey:
            QMessageBox.critical(self, "错误", "请输入组合按键")
            return
        
        # 解析组合按键，如 "Ctrl+Alt+Del" 转换为 ["ctrl", "alt", "del"]
        keys: List[str] = [k.strip().lower() for k in hotkey.split('+')]
        
        # 验证组合按键的有效性
        if not keys:
            QMessageBox.critical(self, "错误", "请输入有效的组合按键")
            return
        
        step: Dict[str, Any] = {
            'type': 'hotkey',
            'keys': keys
        }
        
        self.add_step_with_insert_mode(step)
    
    def add_text(self) -> None:
        """添加输入文本步骤"""
        # 检查剪切板按钮状态
        is_clipboard_mode = hasattr(self, 'text_clipboard_btn') and self.text_clipboard_btn.isChecked()
        
        if is_clipboard_mode:
            # 剪切板模式：文本为空，只标记模式
            text = ""
        else:
            # 正常从输入框获取内容
            text = self.text_entry.text()
            
            # 检查输入内容是否为空
            if not text:
                from PySide2.QtWidgets import QMessageBox
                QMessageBox.warning(self, "警告", "输入文本不能为空")
                return
        
        step: Dict[str, Any] = {
            'type': 'text',
            'text': text,
            'clipboard_mode': is_clipboard_mode
        }
        
        self.add_step_with_insert_mode(step)
    
    def add_clipboard(self) -> None:
        """添加置剪切板步骤"""
        # 获取选择的列和行
        selected_column = self.clipboard_combobox.currentText()
        selected_row = self.row_combobox.currentText()
        
        step: Dict[str, Any] = {
            'type': 'clipboard',
            'column': selected_column,
            'row': selected_row
        }
        
        # 检查是否需要自动添加等待时间和组合键
        if hasattr(self, 'clipboard_auto_check') and self.clipboard_auto_check.isChecked():
            # 先添加置剪切板步骤（内部会正确计算 insert_position / 更新 _last_insert_index / 高亮）
            # wait/hotkey 的插入位置不能依赖 cursor.blockNumber() —— setHtml 后选区已失效
            self.add_step_with_insert_mode(step, self.insert_mode)

            # 用 _last_insert_index 推导 wait 和 hotkey 的插入位置
            # 如果 add_step_with_insert_mode 内部又补了 auto_wait，要跳过那个 wait 之后
            clipboard_idx = self._last_insert_index
            insert_base = clipboard_idx + 1
            # 如果 clipboard auto_check 与 auto_wait_check 同时开了，内部已补了一个 wait
            # 我们的 wait/hotkey 仍然插在 clipboard 之后即可（顺序可接受）
            self.steps.insert(insert_base, {'type': 'wait', 'time': 200})
            self.steps.insert(insert_base + 1, {'type': 'hotkey', 'keys': ['ctrl', 'v']})

            # 高亮 clipboard step（wait/hotkey 紧跟在后面，用户一眼能看到）
            QTimer.singleShot(0, lambda idx=clipboard_idx: self.update_code_text(highlight_index=idx))
        else:
            # 直接添加置剪切板步骤
            self.add_step_with_insert_mode(step, self.insert_mode)
    
    def on_mode_changed(self, text: str) -> None:
        """处理模式切换事件：数据模式专属控件整行隐藏/显示"""
        is_data = (text == "数据模式")

        # —— 组 A：clipboard_frame 整行隐藏（置剪切板只有数据模式才有意义）——
        self.clipboard_frame.setVisible(is_data)

        # —— 组 B：加载/展示数据按钮始终可见 ——
        # 不隐藏 load_data_btn / show_data_btn

        # —— 组 B-补充：执行方式的"逐行"选项隐藏（只有数据模式才有数据行可逐行）——
        self.line_by_line_radio.setVisible(is_data)
        # 如果用户切普通模式时恰好选了逐行，自动切回次数模式
        if not is_data and self.line_by_line_radio.isChecked():
            self.count_radio.setChecked(True)

        # current_row_label：普通模式显示灰字状态，数据模式正常显示
        self.current_row_label.setEnabled(is_data)
        if is_data and hasattr(self, 'data_list'):
            if self.data_list:
                total_rows = getattr(self, 'total_data_rows', len(self.data_list))
                self.current_row_label.setText(f"执行行：0/{total_rows}")
            else:
                self.current_row_label.setText("执行行：未加载数据")
        elif is_data:
            self.current_row_label.setText("执行行：未加载数据")
        else:
            self.current_row_label.setText("执行行：普通模式")

        # —— 组 C：逐行模式（下一行）整行隐藏 ——
        self.next_line_label.setVisible(is_data)
        self.next_line_entry.setVisible(is_data)
        self.next_line_btn.setVisible(is_data)
    
    def add_loop(self) -> None:
        """添加循环控制步骤"""
        loop_type = self.loop_combobox.currentText()
        count = self.loop_count_entry.text().strip()
        
        # 验证次数输入
        if loop_type == "开始" and count:
            try:
                loop_count = int(count)
                if loop_count <= 0:
                    QMessageBox.critical(self, "错误", "循环次数必须大于0")
                    return
            except ValueError as e:
                QMessageBox.critical(self, "错误", f"循环次数必须为整数: {str(e)}")
                return
        else:
            loop_count = 1
        
        step: Dict[str, Any] = {
            'type': 'loop',
            'loop_type': loop_type,
            'count': loop_count
        }
        
        self.add_step_with_insert_mode(step)
    
    def add_step_with_insert_mode(self, step: Dict[str, Any], insert_mode: bool = None) -> None:
        """根据插入模式添加步骤"""
        # 检查插入模式是否启用
        if insert_mode is None:
            insert_mode = self.insert_mode

        # —— 决定插入位置：优先顺序：手动选中的行号 > 上次插入位置之后 > 追加到末尾 ——
        insert_at = None   # None = 追加到末尾；有值 = 在索引 insert_at 处 insert

        if insert_mode:
            # ① 优先尊重用户的主动选区（手动选中某行号文本时）
            cursor = self.code_text.textCursor()
            if cursor.hasSelection():
                selected_text = cursor.selectedText().strip()
                if selected_text:
                    line_number_str = selected_text.split('.', 1)[0].strip()
                    if line_number_str.isdigit():
                        line_index = int(line_number_str) - 1
                        if 0 <= line_index <= len(self.steps):
                            insert_at = line_index

            # ② 用户没手动选中 → 用上一次插入位置的"下一行"作为插入点（连续追加）
            if insert_at is None and 0 <= self._last_insert_index < len(self.steps):
                insert_at = self._last_insert_index + 1

            # ③ 还找不到 → 追加到末尾（insert_at 保持 None）

        # —— 执行插入 ——
        if insert_at is not None:
            self.steps.insert(insert_at, step)
            user_step_index = insert_at
            insert_position = insert_at + 1  # 同时用作 auto_wait 中 wait step 的插入点
        else:
            self.steps.append(step)
            user_step_index = len(self.steps) - 1
            insert_position = len(self.steps)

        # 缓存本次插入位置，供下次 insert_mode 连续追加时使用
        self._last_insert_index = user_step_index

        # 检查是否需要自动添加等待时间
        if self.auto_wait_check.isChecked() and step['type'] != 'wait':
            # 获取等待时间值
            try:
                wait_time = int(self.wait_entry.text())
                if wait_time < 0:
                    wait_time = 200  # 默认值
            except ValueError:
                wait_time = 200  # 默认值
            
            # 创建等待时间步骤
            wait_step = {
                'type': 'wait',
                'time': wait_time
            }
            
            # 添加等待时间步骤（紧跟在当前步骤之后）
            if insert_position is not None:
                self.steps.insert(insert_position, wait_step)
            else:
                self.steps.append(wait_step)

        # 更新执行代码显示，并高亮用户刚添加的步骤，自动滚动到该位置
        # 使用 Qt 的异步机制更新 UI，避免频繁 UI 操作导致卡顿
        QTimer.singleShot(0, lambda idx=user_step_index: self.update_code_text(highlight_index=idx))
    
    def set_exec_mode(self) -> None:
        """设置执行模式"""
        if self.interval_radio.isChecked():
            self.exec_mode_var = "interval"
        elif self.count_radio.isChecked():
            self.exec_mode_var = "count"
        elif self.line_by_line_radio.isChecked():
            self.exec_mode_var = "line_by_line"
    
    def update_code_text(self, highlight_index: int = -1) -> None:
        """更新执行代码文本框
        
        Args:
            highlight_index: 需要高亮的步骤索引（从0开始），-1表示不高亮
        """
        # 定义步骤文本生成映射
        step_text_generators: Dict[str, Callable[[Dict[str, Any]], str]] = {
            'mouse_move': self._generate_mouse_move_text,
            'mouse_click': self._generate_mouse_click_text,
            'mouse_drag': self._generate_mouse_drag_text,
            'key_press': self._generate_key_press_text,
            'wait': self._generate_wait_text,
            'hotkey': self._generate_hotkey_text,
            'text': self._generate_text_text,
            'loop': self._generate_loop_text,
            'clipboard': self._generate_clipboard_text,
            'screenshot': self._generate_screenshot_text,
            'scroll': self._generate_scroll_text
        }
        
        # 定义不同操作类型的颜色
        step_colors: Dict[str, str] = {
            'mouse_move': '#C0392B',  # 暗红色 - 鼠标移动
            'mouse_click': '#229954',  # 暗绿色 - 鼠标按键
            'key_press': '#2980B9',  # 暗蓝色 - 键盘按键
            'wait': '#094A3E',  # 暗青色 - 等待时间
            'hotkey': '#D35400',  # 暗黄色 - 组合按键
            'text': '#8E44AD',  # 暗紫色 - 输入文本
            'loop': '#148F77',  # 暗青色 - 循环执行
            'clipboard': '#000000',  # 黑色 - 置剪切板
            'screenshot': '#7D3C98',  # 暗紫色 - 加载截图
            'scroll': '#6C3483',   # 深紫色 - 滚轮
            'mouse_drag': '#1A5276'  # 深蓝色 - 鼠标拖动
        }
        
        # 构建完整的代码文本，一次性更新UI
        code_lines = []
        for i, step in enumerate(self.steps):
            generator = step_text_generators.get(step['type'])
            if generator:
                text = generator(step)
                # 获取当前步骤的颜色
                color = step_colors.get(step['type'], '#000000')  # 默认黑色
                
                # 关键修复：每行包 <div> 而不是用 <br> 分隔
                # Qt QTextDocument 把 <div> 当成 block 边界，<br> 只是软换行
                # 所以原来所有 span 塞在一个 <pre> 里 → blockCount=1
                # 现在每行一个 <div> → blockCount == len(steps) ✓
                if i == highlight_index:
                    code_lines.append(
                        f"<div style='background-color:#ffeb3b; color:#00796b; font-weight:bold;'>"
                        f"<span style='font-family: Courier New; font-size: 8pt;'>► {i+1:3d}. {text}</span>"
                        f"</div>"
                    )
                else:
                    code_lines.append(
                        f"<div>"
                        f"<span style='font-family: Courier New; font-size: 8pt; color:{color};'>{i+1:3d}. {text}</span>"
                        f"</div>"
                    )
        
        # 生成 HTML（去掉外层 <pre>，因为 <div> 本身就是 block 元素）
        new_code_text = ''.join(code_lines)
        
        # 更新 UI
        self.code_text.setHtml(new_code_text)
        
        # 如果需要高亮，自动滚动到高亮行
        if highlight_index >= 0 and highlight_index < self.code_text.document().blockCount():
            # 用 QTextCursor 从文档起点逐行下移到目标行，再通过 cursorRect 取精确像素坐标
            # PySide2 的 QTextDocument 没有 .block() 方法，这是兼容写法
            cursor = QTextCursor(self.code_text.document())
            cursor.movePosition(QTextCursor.Start)
            for _ in range(highlight_index):
                if not cursor.movePosition(QTextCursor.Down):
                    break
            block_rect = self.code_text.cursorRect(cursor)
            scrollbar = self.code_text.verticalScrollBar()
            # 让高亮行尽量滚到可视区域中间，便于看清上下文
            target_position = max(0, int(block_rect.top()) - scrollbar.pageStep() // 2)
            scrollbar.setValue(target_position)
    
    def _generate_mouse_move_text(self, step: Dict[str, Any]) -> str:
        """生成鼠标移动步骤的文本表示"""
        if 'x' in step and 'y' in step:
            click_text = step.get('click_type', '单击') if step.get('click', False) else ""
            
            # 检查步骤是否使用步长设置
            if step.get('use_step', False):
                direction = step.get('step_direction', 'y坐标')
                if direction == "x坐标":
                    return f'[鼠标移动],"X","{step["y"]}","{click_text}"'
                else:  # y坐标
                    return f'[鼠标移动],"{step["x"]}","Y","{click_text}"'
            else:
                return f'[鼠标移动],"{step["x"]}","{step["y"]}","{click_text}"'
        else:
            return '[鼠标移动],"","","",""'
    
    def _generate_mouse_click_text(self, step: Dict[str, Any]) -> str:
        """生成鼠标点击步骤的文本表示"""
        button_map = {
            "left": "左键",
            "right": "右键",
            "middle": "中键"
        }
        button_text = button_map.get(step.get('button', "left"), "左键")
        click_type = step.get('click_type', '单击')
        
        if click_type == "按下放开":
            direction = step.get('drag_direction', 'x')
            pixels = step.get('drag_pixels', 100)
            return f'[鼠标按键],"{button_text}","{click_type}","{direction},{pixels}"'
        else:
            return f'[鼠标按键],"{button_text}","{click_type}",""'
    
    def _generate_mouse_drag_text(self, step: Dict[str, Any]) -> str:
        """生成鼠标拖动步骤的文本表示"""
        button_map = {"left": "左键", "right": "右键", "middle": "中键"}
        button_text = button_map.get(step.get('button', 'left'), '左键')
        sx = step.get('start_x', 0)
        sy = step.get('start_y', 0)
        ex = step.get('end_x', 0)
        ey = step.get('end_y', 0)
        dur = step.get('duration_ms', 0)
        return f'[鼠标拖动],"{button_text}","({sx},{sy})→({ex},{ey})","{dur}ms"'
    
    def _generate_key_press_text(self, step: Dict[str, Any]) -> str:
        """生成键盘按键步骤的文本表示"""
        key_type = step.get('key_type', '单击')
        key = Recorder._decode_key_display(step.get('key', ''))
        return f'[键盘按键],"{key_type}","{key}",""'
    
    def _generate_wait_text(self, step: Dict[str, Any]) -> str:
        """生成等待步骤的文本表示"""
        wait_time = step.get('time', 0)
        return f'[等待时间],"{wait_time}","ms",""'
    
    def _generate_hotkey_text(self, step: Dict[str, Any]) -> str:
        """生成组合按键步骤的文本表示"""
        keys = step.get('keys', [])
        # 每个 key 都过一遍控制字符解码，兼容旧 scheme
        keys = [Recorder._decode_key_display(k) for k in keys]
        hotkey_text = " + ".join([str(k).capitalize() for k in keys])
        return f'[组合按键],"{hotkey_text}",""'
    
    def _generate_text_text(self, step: Dict[str, Any]) -> str:
        """生成文本输入步骤的文本表示"""
        text = step.get('text', "")
        is_clipboard_mode = step.get('clipboard_mode', False)
        clipboard_flag = "剪切板" if is_clipboard_mode else ""
        return f'[输入文本],"{text}","","{clipboard_flag}"'
    
    def _generate_clipboard_text(self, step: Dict[str, Any]) -> str:
        """生成置剪切板步骤的文本表示"""
        column = step.get('column', "A")
        row = step.get('row', "1")
        return f'[置剪切板],"{column}","行{row}",""'
    
    def _generate_screenshot_text(self, step: Dict[str, Any]) -> str:
        """生成加载截图步骤的文本表示"""
        filename = step.get('filename', "")
        return f'[加载截图],"{filename}",""'
    
    def _generate_loop_text(self, step: Dict[str, Any]) -> str:
        """生成循环控制步骤的文本表示"""
        loop_type = step.get('loop_type', "开始")
        count = step.get('count', 1)
        if loop_type == "开始":
            return f'[循环执行],"{loop_type}","{count}","次"'
        else:
            return f'[循环执行],"{loop_type}","",""'

    def _generate_scroll_text(self, step: Dict[str, Any]) -> str:
        """生成滚轮步骤的文本表示"""
        direction = step.get('direction', 'down')
        amount = step.get('amount', 3)
        dir_text = "上滚" if direction == 'up' else "下滚"
        return f'[滚轮],"{dir_text}","{amount}",""'
    
    def execute_steps(self) -> None:
        """执行步骤"""
        # 定义步骤执行映射
        step_executors: Dict[str, Callable[[Dict[str, Any], int], None]] = {
            'mouse_move': self._execute_mouse_move,
            'mouse_click': self._execute_mouse_click,
            'key_press': self._execute_key_press,
            'wait': self._execute_wait,
            'hotkey': self._execute_hotkey,
            'text': self._execute_text,
            'clipboard': self._execute_clipboard,
            'screenshot': self._execute_screenshot,
            'scroll': self._execute_scroll,
            'mouse_drag': self._execute_mouse_drag
        }
        
        # 步骤类型的中文显示名称
        step_type_names = {
            'mouse_move': '鼠标移动',
            'mouse_click': '鼠标按键',
            'mouse_drag': '鼠标拖动',
            'key_press': '键盘按键',
            'wait': '等待时间',
            'hotkey': '组合按键',
            'text': '输入文本',
            'clipboard': '置剪切板',
            'screenshot': '加载截图',
            'loop': '循环控制',
            'scroll': '鼠标滚轮'
        }
        
        try:
            # —— 读取回放速度倍率（0.5x ~ 10x）——
            speed_text = self.speed_combobox.currentText()
            self.replay_speed = float(speed_text.rstrip('x'))
            logger.info(f"回放速度: {self.replay_speed}x")

            # —— 设置 pyautogui PAUSE 并按速度倍率缩放 ——
            # 压缩前 PAUSE=0 导致连续 pyautogui 调用太密集，应用跟不上
            # 压缩后 step 数量已经很少，每个 pyautogui 调用后 50ms 足够
            _old_pause = pyautogui.PAUSE
            pyautogui.PAUSE = 0.05 / self.replay_speed
            
            index = 0
            loop_stack = []  # 存储循环开始的索引、剩余次数和当前循环索引
            
            logger.info(f"开始执行 {len(self.steps)} 个步骤...")
            
            while index < len(self.steps) and self.running:
                # —— 暂停检查 ——
                if self.paused:
                    self._flash_status("⏸ 执行已暂停（当前步骤：准备中），点击继续恢复", "warning", duration=0)
                    while self.paused and self.running:
                        time.sleep(0.1)
                    if not self.running:
                        break
                    self._flash_status("▶ 继续执行", "info")
                # —— 暂停检查结束 ——

                # 更新当前步骤索引和进度显示
                step = self.steps[index]
                step_type_name = step_type_names.get(step.get('type'), '未知操作')
                progress_percentage = int((index + 1) / len(self.steps) * 100)
                
                logger.info(f"[{index+1}/{len(self.steps)}] 执行: {step_type_name}")
                
                # 创建进度更新事件
                class ProgressUpdateEvent(QEvent):
                    def __init__(self, step_index, step_name, progress, loop_info=None, outer_round=1, outer_total=None):
                        super().__init__(QEvent.User)
                        self.progress_update = True
                        self.step_index = step_index
                        self.step_name = step_name
                        self.progress = progress
                        self.loop_info = loop_info  # [(current_loop_index, total_count), ...] 脚本内部循环
                        self.outer_round = outer_round   # 外层执行模式当前第几轮（count/interval）
                        self.outer_total = outer_total   # 外层执行模式固定总次数（count 模式有值，interval 为 None）
                
                # 组装循环显示信息（四元组: (start_index, total_count, remaining_count, current_index)）
                _loop_info = [(li[3] + 1, li[1]) for li in loop_stack] if loop_stack else None
                _outer_round = getattr(self, '_execution_round', 1) if hasattr(self, '_execution_round') else 1
                _outer_total = getattr(self, '_execution_total', None) if hasattr(self, '_execution_total') else None
                QCoreApplication.postEvent(
                    self, 
                    ProgressUpdateEvent(index, step_type_name, progress_percentage, _loop_info, _outer_round, _outer_total)
                )
                
                # 稍微延迟以确保UI更新
                time.sleep(0.01)
                step = self.steps[index]
                step_type = step.get('type')
                
                try:
                    if step_type == 'loop':
                        loop_type = step.get('loop_type')
                        if loop_type == '开始':
                            # 开始一个新循环
                            count = step.get('count', 1)
                            # 确保循环次数为正整数
                            if count <= 0:
                                count = 1
                            
                            logger.info(f"  -> 循环开始 (次数: {count})")
                            
                            # 循环开始时清空捕获内容和剪贴板，防止数据串扰
                            if hasattr(self, 'clear_capture_content'):
                                # 通过事件发送到主线程执行，避免线程安全问题
                                class ClearCaptureEvent(QEvent):
                                    def __init__(self):
                                        super().__init__(QEvent.User)
                                        self.clear_capture = True
                                QCoreApplication.postEvent(self, ClearCaptureEvent())
                            
                            loop_stack.append((index, count, count, 0))  # (start_index, total_count, remaining_count, current_index)
                            index += 1
                        elif loop_type == '结束':
                            # 结束当前循环
                            if loop_stack:
                                start_index, total_count, remaining_count, current_loop_index = loop_stack.pop()
                                remaining_count -= 1
                                if remaining_count > 0:
                                    # 循环次数未完成，回到循环开始
                                    # 在回到循环开始前，清空捕获内容和剪贴板
                                    if hasattr(self, 'clear_capture_content'):
                                        self.clear_capture_content()
                                    
                                    logger.info(f"  -> 循环继续 (剩余次数: {remaining_count})")
                                    loop_stack.append((start_index, total_count, remaining_count, current_loop_index + 1))
                                    index = start_index + 1
                                else:
                                    # 循环次数完成，继续执行
                                    logger.info(f"  -> 循环结束")
                                    index += 1
                            else:
                                # 没有对应的循环开始，跳过
                                logger.warning(f"  -> 警告: 找到'循环结束'但没有对应的'循环开始'")
                                index += 1
                    else:
                        # 执行普通步骤
                        executor = step_executors.get(step_type)
                        if executor:
                            # 获取当前循环索引：四元组 → [2] 是 current_loop_index
                            current_loop_index = loop_stack[-1][3] if loop_stack else 0
                            executor(step, current_loop_index)
                            logger.info(f"  ✓ {step_type_name} 执行完成")
                        else:
                            # 未知步骤类型
                            logger.error(f"  ✗ 未知的步骤类型: {step_type}")
                            raise ValueError(f"未知的步骤类型: {step_type}")
                        index += 1
                except Exception as e:
                    # 捕获单个步骤执行错误
                    error_msg = f"执行第 {index + 1} 步({step_type_name})时出错: {str(e)}"
                    logger.error(f"  ✗ {error_msg}", exc_info=True)
                    # 使用QTimer确保在主线程显示错误信息
                    QTimer.singleShot(0, lambda: QMessageBox.critical(self, "执行错误", error_msg))
                    break
            
            # 检查是否有未闭合的循环
            if loop_stack:
                # 有未闭合的循环，显示警告信息
                logger.warning(f"执行完成，但有 {len(loop_stack)} 个未闭合的循环")
                QTimer.singleShot(0, lambda: QMessageBox.warning(self, "警告", f"执行完成，但有 {len(loop_stack)} 个未闭合的循环"))
            
            # 执行完成后清除高亮
            class ClearHighlightEvent(QEvent):
                def __init__(self):
                    super().__init__(QEvent.User)
                    self.clear_highlight = True
            QCoreApplication.postEvent(self, ClearHighlightEvent())
            
            logger.info(f"=== 执行完成 ===")
            
        except Exception as e:
            # 捕获其他错误
            logger.error(f"执行过程中发生错误: {str(e)}", exc_info=True)
            # 使用QTimer确保在主线程显示错误信息
            QTimer.singleShot(0, lambda: QMessageBox.critical(self, "错误", f"执行过程中发生错误: {str(e)}"))
        finally:
            # 恢复 pyautogui.PAUSE
            pyautogui.PAUSE = _old_pause
            # 使用QApplication.postEvent在主线程更新UI
            # 只有在执行过程中发生错误时才更新按钮状态
            if not self.running:
                QCoreApplication.postEvent(self, QEvent(QEvent.User))
    
    def _execute_mouse_move(self, step: Dict[str, Any], current_loop_index: int = 0) -> None:
        """执行鼠标移动步骤"""
        try:
            x = step.get('x', 0)
            y = step.get('y', 0)
            # 确保坐标是有效的数字
            x = int(x) if isinstance(x, (str, float)) else x
            y = int(y) if isinstance(y, (str, float)) else y
            
            # 检查步骤是否使用步长设置
            if step.get('use_step', False):
                try:
                    step_value = int(step.get('step_value', '40'))
                    direction = step.get('step_direction', 'y坐标')
                    if direction == "x坐标":
                        x = x + current_loop_index * step_value
                    else:  # y坐标
                        y = y + current_loop_index * step_value
                except ValueError:
                    pass
            
            pyautogui.moveTo(x, y, duration=0)
            if step.get('click', False):
                click_type = step.get('click_type', '单击')
                if click_type == '双击':
                    pyautogui.doubleClick()
                else:
                    pyautogui.click()
        except Exception as e:
            # 记录错误日志
            logger.error(f"执行鼠标移动时出错: {str(e)}")
            # 捕获异常，确保程序不会崩溃
            pass
    
    def _execute_mouse_click(self, step: Dict[str, Any], current_loop_index: int = 0) -> None:
        """执行鼠标点击步骤"""
        try:
            click_type = step.get('click_type', '单击')
            button = step.get('button', 'left')
            # 鼠标点击本身就是激活窗口的方式（点哪里哪里获得焦点），不需要额外 activate

            if click_type == '按下放开':
                # 执行按下放开操作（拖动）
                direction = step.get('drag_direction', 'x')
                pixels = step.get('drag_pixels', 100)
                
                # 获取当前鼠标位置
                current_x, current_y = pyautogui.position()
                
                # 计算目标位置，确保方向判断不区分大小写
                if direction.lower() == 'x':
                    target_x = current_x + pixels
                    target_y = current_y
                else:  # y
                    target_x = current_x
                    target_y = current_y + pixels
                
                # 按速度缩放拖动时长
                scale = getattr(self, 'replay_speed', 1.0) or 1.0
                drag_dur = 0.2 / scale
                # 按下鼠标
                pyautogui.mouseDown(button=button)
                # 移动鼠标
                pyautogui.moveTo(target_x, target_y, duration=drag_dur)
                # 放开鼠标
                pyautogui.mouseUp(button=button)
            else:
                # 处理其他点击类型
                click_executors: Dict[str, Callable[[], None]] = {
                    '单击': lambda: pyautogui.click(button=button, clicks=1),
                    '双击': lambda: pyautogui.click(button=button, clicks=2),
                    '按下': lambda: pyautogui.mouseDown(button=button),
                    '放开': lambda: pyautogui.mouseUp(button=button)
                }
                
                executor = click_executors.get(click_type)
                if executor:
                    executor()
        except Exception as e:
            # 记录错误日志
            logger.error(f"执行鼠标点击时出错: {str(e)}")
            # 捕获异常，确保程序不会崩溃
            pass
    
    def _execute_key_press(self, step: Dict[str, Any], current_loop_index: int = 0) -> None:
        """执行键盘按键步骤"""
        try:
            key = step.get('key', '')
            key_type = step.get('key_type', '单击')
            self._ensure_focus_at_mouse()
            
            key_executors: Dict[str, Callable[[], None]] = {
                '单击': lambda: pyautogui.press(key),
                '按住': lambda: pyautogui.keyDown(key),
                '松开': lambda: pyautogui.keyUp(key)
            }
            
            executor = key_executors.get(key_type)
            if executor:
                executor()
        except Exception as e:
            # 记录错误日志
            logger.error(f"执行键盘按键时出错: {str(e)}")
            # 捕获异常，确保程序不会崩溃
            pass
    
    def _execute_wait(self, step: Dict[str, Any], current_loop_index: int = 0) -> None:
        """执行等待步骤（按回放速度倍率缩放）"""
        try:
            wait_time = step.get('time', 0)
            # 确保等待时间是有效的数字
            wait_time = float(wait_time) if isinstance(wait_time, str) else wait_time
            # 确保等待时间是非负数
            wait_time = max(0, wait_time)
            # 按回放速度倍率缩放（速度快 → 等待短，速度慢 → 等待长）
            scale = getattr(self, 'replay_speed', 1.0) or 1.0
            wait_time = wait_time / scale
            self._interruptible_sleep(wait_time / 1000)
        except Exception as e:
            # 记录错误日志
            logger.error(f"执行等待时出错: {str(e)}")
            # 捕获异常，确保程序不会崩溃
            pass
    
    def _ensure_focus_at_mouse(self) -> None:
        """把鼠标当前位置下的窗口强制置顶 + 点击聚焦（纯 ctypes 实现，不依赖 pywin32）"""
        try:
            mx, my = pyautogui.position()
            import pygetwindow as _gw
            import ctypes
            from ctypes import wintypes

            user32 = ctypes.windll.user32
            kernel32 = ctypes.windll.kernel32
            SW_RESTORE = 9
            SW_SHOWNORMAL = 1
            SW_SHOW = 5

            best_window = None
            best_hwnd = None
            for w in _gw.getAllWindows():
                if (w.left <= mx <= w.left + w.width and
                    w.top <= my <= w.top + w.height and
                    w.width > 50 and w.height > 50):
                    best_window = w
                    # 用 ctypes 找 hwnd（pygetwindow 有时 _hWnd 不可靠）
                    title_clean = w.title.lstrip('*').strip()
                    hwnd = user32.FindWindowW(None, title_clean)
                    if not hwnd:
                        hwnd = user32.FindWindowW(None, w.title)
                    best_hwnd = hwnd
                    break

            if best_window is None:
                return  # 没找到窗口，直接发按键

            # —— 用 ctypes 强制置顶（只前置，不改变窗口大小状态！）——
            hwnd = best_hwnd
            if hwnd:
                # 检查最小化状态 → 只 restore 最小化，不动最大化
                if user32.IsIconic(hwnd):
                    user32.ShowWindow(hwnd, SW_RESTORE)
                    self._interruptible_sleep(0.4)
                # 置顶（不变大小）
                user32.BringWindowToTop(hwnd)
                # 强制设为前台（需要先 AttachThreadInput 绕过 UIPI）
                current_tid = kernel32.GetCurrentThreadId()
                foreground = user32.GetForegroundWindow()
                if foreground:
                    fg_tid = user32.GetWindowThreadProcessId(foreground, None)
                    if fg_tid != current_tid:
                        user32.AttachThreadInput(current_tid, fg_tid, True)
                user32.SetForegroundWindow(hwnd)
                # 解绑
                if foreground and fg_tid != current_tid:
                    user32.AttachThreadInput(current_tid, fg_tid, False)
                self._interruptible_sleep(0.3)  # 等窗口完全激活
            # ⚠️ 注意：绝对不能再 pyautogui.click()！那会取消已有的选中/焦点！
            # ctypes SetForegroundWindow + AttachThreadInput 已经足够把窗口拉到前台

            logger.info(f"  ✓ 自动激活窗口: '{best_window.title}' @ ({mx},{my}) hwnd={best_hwnd}")
        except Exception as _e:
            logger.warning(f"  ⚠️ 自动激活窗口失败: {_e}（将直接发按键，可能发到错误窗口）")

    def _execute_hotkey(self, step: Dict[str, Any], current_loop_index: int = 0) -> None:
        """执行组合按键步骤"""
        try:
            keys = step.get('keys', [])
            if not isinstance(keys, list):
                keys = [keys]
            if keys:
                # —— 解码：把 step 里存的 \x16 / \x03 控制字符转成 pyautogui 认识的键名 ——
                keys = [Recorder._decode_key_display(k) for k in keys]
                # 过滤掉空字符串
                keys = [k for k in keys if k]
                if not keys:
                    return
                # —— 自动焦点激活 ——
                self._ensure_focus_at_mouse()
                # 诊断：只对 ctrl+c / ctrl+x 检查剪贴板变化（ctrl+v 是粘贴，不会改变剪贴板）
                _cb_check = any(k in ('c', 'x') for k in keys)
                _cb_before = 'N/A'
                if _cb_check:
                    try:
                        import pyperclip as _pc
                        _cb_before = _pc.paste()[:60]
                    except Exception:
                        _cb_before = 'ERR'
                pyautogui.hotkey(*keys)
                self._interruptible_sleep(0.35)  # 等 Windows 处理剪贴板
                if _cb_check:
                    try:
                        import pyperclip as _pc
                        _cb_after = _pc.paste()[:60]
                    except Exception:
                        _cb_after = 'ERR'
                    logger.info(f"  [hotkey] keys={keys} 剪贴板: [{_cb_before}] → [{_cb_after}] {'✅ 已更新' if _cb_after != _cb_before else '⚠️ 没变！'}")
                else:
                    logger.info(f"  [hotkey] keys={keys} 执行完成")
        except Exception as e:
            logger.error(f"执行组合按键时出错: {str(e)}")
            pass
    
    def _execute_text(self, step: Dict[str, Any], current_loop_index: int = 0) -> None:
        """执行文本输入步骤"""
        try:
            # —— 文本输入发到哪个窗口？必须确保焦点 ——
            self._ensure_focus_at_mouse()
            # 检查是否为剪贴板模式
            is_clipboard_mode = step.get('clipboard_mode', False)
            
            if is_clipboard_mode:
                # 从实时预览的位置获取拼接完成的数据
                if hasattr(self, 'preview_text'):
                    text = self.preview_text.text()
                    # 确保text是字符串
                    text = str(text) if text is not None else ''
                    # 排除默认预览文本
                    if text == "预览效果将显示在这里":
                        text = ""
                else:
                    text = ""
            else:
                # 使用步骤中存储的文本
                text = step.get('text', '')
                # 确保text是字符串
                text = str(text) if text is not None else ''
            
            if text:
                # —— 发送文本到目标窗口 ——
                # pyautogui.typewrite() 只支持 ASCII，中文/Unicode 必须走剪贴板粘贴
                # 所以：只要文本里有非 ASCII 字符，或者用户显式选了剪切板模式 → 走粘贴
                _HAS_NON_ASCII = any(ord(ch) > 127 for ch in text)
                if is_clipboard_mode or _HAS_NON_ASCII:
                    import pyperclip
                    pyperclip.copy(text)
                    self._interruptible_sleep(0.1)
                    pyautogui.hotkey('ctrl', 'v')
                else:
                    # 纯 ASCII 文本（英文/数字/标点），用 typewrite 更干净
                    pyautogui.typewrite(text, interval=0.1)
            
            # 等待输入完成
            self._interruptible_sleep(0.5)
        except Exception as e:
            # 记录错误日志
            logger.error(f"执行文本输入时出错: {str(e)}")
            # 捕获异常，确保程序不会崩溃
            pass
    
    def _execute_clipboard(self, step: Dict[str, Any], current_loop_index: int = 0) -> None:
        """执行置剪切板步骤"""
        try:
            # 获取指定的列
            column = step.get('column', "A")
            
            # 检查是否有数据加载
            if not hasattr(self, 'data_list') or not self.data_list:
                # 数据已消耗完毕，在主线程中显示提示信息
                from PySide2.QtCore import QEvent, QCoreApplication
                class DataCompleteEvent(QEvent):
                    def __init__(self):
                        super().__init__(QEvent.User)
                        self.data_complete = True
                QCoreApplication.postEvent(self, DataCompleteEvent())
                # 停止执行
                self.running = False
                return
            
            # 确保数据列表不为空
            if self.data_list:
                # 将列字母转换为索引
                column_index = 0
                for char in column:
                    column_index = column_index * 26 + (ord(char.upper()) - ord('A') + 1)
                column_index -= 1  # 转换为0-based索引
                
                # 确保列索引在有效范围内
                current_row = self.data_list[0]  # 始终获取列表的第一个元素
                if 0 <= column_index < len(current_row):
                    # 获取对应的数据
                    value = current_row[column_index]
                    # 将数据转换为字符串
                    value_str = str(value) if value is not None else ""
                    # 复制到剪贴板
                    pyperclip.copy(value_str)
        except Exception as e:
            # 记录错误日志
            logger.error(f"执行置剪切板步骤时出错: {str(e)}")
            # 捕获异常，确保程序不会崩溃
            pass
        # 数据已消耗完毕的检查已经在方法开头完成
        # 这里不需要else分支，因为方法开头已经处理了数据为空的情况
    
    def _execute_screenshot(self, step: Dict[str, Any], current_loop_index: int = 0) -> None:
        """执行加载截图步骤"""
        try:
            filename = step.get('filename', "")
            logger.info(f"  -> 加载截图: {filename}")
            if filename:
                self.load_and_match_screenshot(filename)
        except Exception as e:
            logger.error(f"执行加载截图步骤时出错: {str(e)}", exc_info=True)
            pass

    def _execute_scroll(self, step: Dict[str, Any], current_loop_index: int = 0) -> None:
        """执行滚轮步骤（滚轮发到当前活动窗口，必须先确保焦点）"""
        try:
            self._ensure_focus_at_mouse()
            direction = step.get('direction', 'down')
            amount = step.get('amount', 3)
            # pyautogui.scroll(正整数 = 上滚，负整数 = 下滚)
            pyautogui.scroll(amount if direction == 'up' else -amount)
        except Exception as e:
            logger.error(f"执行滚轮时出错: {str(e)}")
            pass

    def _execute_mouse_drag(self, step: Dict[str, Any], current_loop_index: int = 0) -> None:
        """执行鼠标拖动步骤：从起点按住鼠标拖到终点"""
        try:
            # 鼠标拖动起点 moveTo + mouseDown 本身就会激活窗口，不需要额外 activate
            button = step.get('button', 'left')
            start_x = step.get('start_x', 0)
            start_y = step.get('start_y', 0)
            end_x = step.get('end_x', 0)
            end_y = step.get('end_y', 0)
            duration_ms = step.get('duration_ms', 300)
            # 按回放速度倍率缩放 duration
            scale = getattr(self, 'replay_speed', 1.0) or 1.0
            duration_ms = duration_ms / scale
            # pyautogui.dragTo 接收 duration 参数（秒）
            duration = max(duration_ms, 50) / 1000.0  # 至少 50ms，避免瞬时拖动
            pyautogui.moveTo(start_x, start_y, duration=0)
            pyautogui.dragTo(end_x, end_y, duration=duration, button=button)
        except Exception as e:
            logger.error(f"执行鼠标拖动时出错: {str(e)}")
            pass
    
    def _execute_from_selected(self, start_idx: int) -> None:
        """从选中的步骤行开始执行到末尾（调试利器）
        
        复用 start_execution 的大部分初始化逻辑，只是 execute_steps 从 start_idx 而非 0 开始。
        """
        # —— 校验 ——
        if not self.steps:
            self._flash_status("✗ 没有操作步骤", "error")
            return
        if start_idx < 0 or start_idx >= len(self.steps):
            self._flash_status(f"✗ 起始索引无效: {start_idx+1}", "error")
            return
        if self.running:
            self._flash_status("✗ 已有执行任务在进行，请先停止", "error")
            return

        # —— 初始化状态（复用 start_execution 的准备逻辑）——
        if hasattr(self, 'clear_capture_content'):
            self.clear_capture_content()

        self.running = True
        self.paused = False
        self.start_btn.setText("停止执行")
        self.pause_btn.setEnabled(True)
        self.pause_btn.setText("暂停")

        # 进度条
        remaining = len(self.steps) - start_idx
        self.execution_progress_label.setText(f"▶ 从第 {start_idx+1} 行开始执行（剩余 {remaining} 步）")
        self.execution_progress_label.setStyleSheet('''
            QLabel {
                background-color: #e1f5fe;
                border: 2px solid #0288d1;
                border-radius: 4px;
                padding: 5px;
                font-size: 9pt;
                font-weight: bold;
                color: #01579b;
            }
        ''')
        self._flash_status(f"▶ 从第 {start_idx+1} 行开始执行，共 {remaining} 步", "info", duration=4000)
        self.play_start_sound()
        logger.info(f"=== 从第 {start_idx+1}/{len(self.steps)} 行开始执行（调试模式，剩余 {remaining} 步） ===")

        # —— 启动线程 ——
        orig_exec_mode = self.exec_mode_var
        logger.info(f"起始执行模式: {orig_exec_mode}")

        def run_from_here() -> None:
            try:
                # 用 execute_steps 的完整逻辑但传入起始索引
                self._execute_steps_from(start_idx)
            finally:
                if self.running:
                    self.running = False
                QCoreApplication.postEvent(self, QEvent(QEvent.User))
                time.sleep(0.1)
                self.execution_thread = None

        self.execution_thread = threading.Thread(target=run_from_here)
        self.execution_thread.daemon = True
        self.execution_thread.start()

    def _execute_steps_from(self, start_index: int) -> None:
        """从 start_index 开始执行到末尾（execute_steps 的"截断"版本）
        
        复用原始 execute_steps 的全部逻辑（loop 栈、暂停检查、_interruptible_sleep 等），
        只是 index 不从 0 开始，loop_stack 也从空开始——
        前面未闭合的循环不继承，因为从中间跑不应该依赖前面的循环上下文。
        """
        step_type_names = {
            'mouse_move': '鼠标移动',
            'mouse_click': '鼠标按键',
            'key_press': '键盘按键',
            'wait': '等待时间',
            'hotkey': '组合按键',
            'text': '输入文本',
            'clipboard': '置剪切板',
            'loop': '循环控制',
            'screenshot': '加载截图',
            'scroll': '鼠标滚轮',
            'mouse_drag': '鼠标拖动'
        }

        # 速度倍率 & pyautogui PAUSE
        speed_text = self.speed_combobox.currentText()
        self.replay_speed = float(speed_text.rstrip('x'))
        _old_pause = pyautogui.PAUSE
        pyautogui.PAUSE = 0.05 / self.replay_speed

        # 构造 truncated step_executors（引用原始 executor 字典，内容一样）
        # 直接用原始字典就行
        step_executors = {
            'mouse_move': self._execute_mouse_move,
            'mouse_click': self._execute_mouse_click,
            'mouse_drag': self._execute_mouse_drag,
            'key_press': self._execute_key_press,
            'wait': self._execute_wait,
            'hotkey': self._execute_hotkey,
            'text': self._execute_text,
            'clipboard': self._execute_clipboard,
            'screenshot': self._execute_screenshot,
            'scroll': self._execute_scroll,
        }

        index = start_index
        loop_stack: list = []  # 从空开始，不继承前面的循环

        try:
            while index < len(self.steps) and self.running:
                # —— 暂停检查 ——
                if self.paused:
                    self._flash_status("⏸ 执行已暂停，点击继续恢复", "warning", duration=0)
                    while self.paused and self.running:
                        time.sleep(0.1)
                    if not self.running:
                        break
                    self._flash_status("▶ 继续执行", "info")

                step = self.steps[index]
                step_type_name = step_type_names.get(step.get('type'), '未知操作')
                progress_percentage = int((index - start_index + 1) / (len(self.steps) - start_index) * 100) if len(self.steps) > start_index else 100

                logger.info(f"[{index+1}/{len(self.steps)}] 执行: {step_type_name}")

                class ProgressUpdateEvent(QEvent):
                    def __init__(self, step_index, step_name, progress):
                        super().__init__(QEvent.User)
                        self.progress_update = True
                        self.step_index = step_index
                        self.step_name = step_name
                        self.progress = progress

                QCoreApplication.postEvent(
                    self,
                    ProgressUpdateEvent(index, step_type_name, progress_percentage)
                )

                self._interruptible_sleep(0.01)
                step = self.steps[index]
                step_type = step.get('type')

                try:
                    if step_type == 'loop':
                        loop_type = step.get('loop_type')
                        if loop_type == '开始':
                            count = step.get('count', 1)
                            if count <= 0:
                                count = 1
                            loop_stack.append((index, count, count, 0))
                            logger.info(f"  -> 循环开始 (次数: {count})")
                            index += 1
                        elif loop_type == '结束':
                            if loop_stack:
                                start_index_lp, total_count, remaining_count, current_loop_index = loop_stack.pop()
                                remaining_count -= 1
                                if remaining_count > 0:
                                    logger.info(f"  -> 循环继续 (剩余次数: {remaining_count})")
                                    loop_stack.append((start_index_lp, total_count, remaining_count, current_loop_index + 1))
                                    index = start_index_lp + 1
                                else:
                                    logger.info(f"  -> 循环结束")
                                    index += 1
                            else:
                                logger.warning(f"  -> 警告: 找到'循环结束'但没有对应的'循环开始'")
                                index += 1
                    else:
                        executor = step_executors.get(step_type)
                        if executor:
                            current_loop_index = loop_stack[-1][3] if loop_stack else 0
                            executor(step, current_loop_index)
                            logger.info(f"  ✓ {step_type_name} 执行完成")
                        else:
                            raise ValueError(f"未知的步骤类型: {step_type}")
                        index += 1
                except Exception as e:
                    error_msg = f"执行第 {index + 1} 步({step_type_name})时出错: {str(e)}"
                    logger.error(f"  ✗ {error_msg}", exc_info=True)
                    QTimer.singleShot(0, lambda: QMessageBox.critical(self, "执行错误", error_msg))
                    break

            if loop_stack:
                logger.warning(f"执行完成，但有 {len(loop_stack)} 个未闭合的循环")

            # 清除高亮
            class ClearHighlightEvent(QEvent):
                def __init__(self):
                    super().__init__(QEvent.User)
                    self.clear_highlight = True
            QCoreApplication.postEvent(self, ClearHighlightEvent())
            logger.info(f"=== 从第 {start_index+1} 行开始的执行完成 ===")

        except Exception as e:
            logger.error(f"_execute_steps_from 异常: {e}", exc_info=True)
        finally:
            pyautogui.PAUSE = _old_pause
            logger.info("pyautogui.PAUSE 已恢复")

    def play_start_sound(self):
        """播放开始执行的提示音"""
        try:
            winsound.Beep(1000, 200)  # 1000Hz，200ms
        except Exception as e:
            # 记录错误日志
            logger.error(f"播放开始提示音时出错: {str(e)}")
            # 捕获异常，确保程序不会崩溃
            pass
    
    def play_stop_sound(self):
        """播放停止执行的提示音"""
        try:
            winsound.Beep(800, 200)  # 800Hz，200ms
        except Exception as e:
            # 记录错误日志
            logger.error(f"播放停止提示音时出错: {str(e)}")
            # 捕获异常，确保程序不会崩溃
            pass
    
    def start_execution(self) -> None:
        """开始执行"""
        logger.info("=== 开始执行 ===")
        
        if self.running:
            # 停止执行
            self.running = False
            self.paused = False
            # 立即更新按钮文本，确保UI响应
            self.start_btn.setText("开始执行")
            self.pause_btn.setEnabled(False)
            self.pause_btn.setText("暂停")
            # 禁用下一行按钮
            self.next_line_btn.setEnabled(False)
            # 等待线程结束并清理
            if self.execution_thread:
                start_time = time.time()
                # 最多等待0.5秒
                while self.execution_thread and self.execution_thread.is_alive() and time.time() - start_time < 0.5:
                    time.sleep(0.1)
                # 重置线程对象
                self.execution_thread = None
            # 播放停止执行的提示音
            self.play_stop_sound()
            logger.info("执行已停止")
            # 显示停止执行的消息
            QTimer.singleShot(0, lambda: QMessageBox.information(self, "执行停止", "自动化执行已成功停止"))
        else:
            # 检查是否有未完成的线程
            if self.execution_thread and self.execution_thread.is_alive():
                # 确保在主线程中显示消息框
                QTimer.singleShot(0, lambda: QMessageBox.warning(self, "警告", "有正在执行的任务，请先停止"))
                return
            
            # 开始执行前清空捕获内容和剪贴板，防止数据串扰
            if hasattr(self, 'clear_capture_content'):
                self.clear_capture_content()
            
            # 重置进度显示
            self.current_step_index = -1
            self.execution_progress_label.setText("执行进度：准备开始...")
            self.execution_progress_label.setStyleSheet('''
                QLabel {
                    background-color: #fff3cd;
                    border: 2px solid #ffc107;
                    border-radius: 4px;
                    padding: 5px;
                    font-size: 9pt;
                    font-weight: bold;
                    color: #856404;
                }
            ''')
            
            # 开始执行
            if not self.steps:
                logger.error("执行失败：没有操作步骤")
                # 确保在主线程中显示消息框
                QTimer.singleShot(0, lambda: QMessageBox.critical(self, "错误", "请先添加操作步骤"))
                return
            
            logger.info(f"总步骤数: {len(self.steps)}")
            
            # 确保数据计数器存在
            if not hasattr(self, 'data_counter'):
                self.data_counter = 0
            # 更新执行行显示
            total_rows = getattr(self, 'total_data_rows', 0)
            self.current_row_label.setText(f"执行行：{self.data_counter}/{total_rows}")
            
            # 检查是否有置剪切板步骤但当前模式不是数据模式
            has_clipboard_step = any(step.get('type') == 'clipboard' for step in self.steps)
            is_data_mode = self.mode_combobox.currentText() == "数据模式"
            
            if has_clipboard_step:
                if not is_data_mode:
                    logger.error("执行失败：包含置剪切板步骤但当前不是数据模式")
                    QMessageBox.warning(self, "警告", "执行代码中包含置剪切板步骤，但当前不是数据模式，请切换到数据模式并加载数据")
                    return
                if not self.data_list:
                    logger.error("执行失败：包含置剪切板步骤但数据列表为空")
                    QMessageBox.warning(self, "警告", "执行代码中包含置剪切板步骤，但尚未加载数据，请先加载Excel数据")
                    return
            
            # 验证输入参数
            try:
                exec_mode = self.exec_mode_var
                
                if exec_mode == 'count':
                    count = int(self.count_entry.text())
                    if count <= 0:
                        logger.error(f"执行失败：执行次数无效: {count}")
                        QMessageBox.critical(self, "错误", "执行次数必须大于0")
                        return
                    logger.info(f"执行模式: 次数模式, 执行次数: {count}")
                elif exec_mode == 'interval':
                    interval = int(self.interval_entry.text())
                    if interval < 0:
                        logger.error(f"执行失败：间隔时间无效: {interval}")
                        QMessageBox.critical(self, "错误", "间隔时间不能为负数")
                        return
                    logger.info(f"执行模式: 间隔模式, 间隔时间: {interval}ms")
                elif exec_mode == 'line_by_line':
                    # 逐行模式：初始化数据计数器
                    if not hasattr(self, 'data_counter'):
                        self.data_counter = 0
                    if not hasattr(self, 'data_list') or not self.data_list:
                        logger.error("执行失败：逐行模式需要加载数据")
                        QMessageBox.warning(self, "警告", "逐行模式需要先加载Excel数据")
                        return
                    logger.info(f"执行模式: 逐行模式, 总行数: {len(self.data_list)}")
            except ValueError as e:
                logger.error(f"执行失败：参数错误 - {str(e)}")
                QMessageBox.critical(self, "错误", f"参数错误: {str(e)}")
                return
            
            # 先播放开始执行的提示音
            self.play_start_sound()
            
            # 更新状态和UI
            self.running = True
            self.paused = False
            self._execution_round = 1      # 默认第 1 轮
            self._execution_total = None    # 默认无固定总次数
            self.start_btn.setText("停止执行")
            self.pause_btn.setEnabled(True)
            self.pause_btn.setText("暂停")
            logger.info("开始执行步骤...")
            
            # 根据执行模式启动线程
            if exec_mode == 'count':
                count = int(self.count_entry.text())
                
                def execute_count() -> None:
                    try:
                        self._execution_total = count  # 固定总次数，给进度事件用
                        for i in range(count):
                            if not self.running:
                                break
                            self._execution_round = i + 1  # 当前第几轮
                            logger.info(f"--- 第 {i+1}/{count} 轮执行开始 ---")
                            
                            # 循环开始时清空捕获内容和剪贴板，防止数据串扰
                            if hasattr(self, 'clear_capture_content'):
                                # 通过事件发送到主线程执行，避免线程安全问题
                                class ClearCaptureEvent(QEvent):
                                    def __init__(self):
                                        super().__init__(QEvent.User)
                                        self.clear_capture = True
                                QCoreApplication.postEvent(self, ClearCaptureEvent())
                            
                            # 检查是否有数据加载
                            has_data = hasattr(self, 'data_list') and self.data_list
                            
                            if not has_data:
                                # 没有数据，直接执行步骤
                                self.execute_steps()
                            else:
                                # 检查数据是否消耗完毕
                                if not self.data_list:
                                    # 数据已消耗完毕，在主线程中显示提示信息
                                    class DataCompleteEvent(QEvent):
                                        def __init__(self):
                                            super().__init__(QEvent.User)
                                            self.data_complete = True
                                    QCoreApplication.postEvent(self, DataCompleteEvent())
                                    # 停止执行
                                    self.running = False
                                    # 更新当前执行行显示
                                    class UpdateRowEvent(QEvent):
                                        def __init__(self, row_text):
                                            super().__init__(QEvent.User)
                                            self.row_text = row_text
                                    total_rows = getattr(self, 'total_data_rows', 0)
                                    QCoreApplication.postEvent(self, UpdateRowEvent(f"执行行：{self.data_counter}/{total_rows}"))
                                    # 提前结束循环
                                    break
                                
                                # 执行步骤（使用当前数据行）
                                self.execute_steps()
                                
                                # 检查是否在执行过程中被停止
                                if not self.running:
                                    break
                                
                                # 移除已使用的数据行
                                self.data_list.pop(0)
                                
                                # 递增数据计数器
                                self.data_counter += 1
                                
                                # 更新当前执行行显示
                                class UpdateRowEvent(QEvent):
                                    def __init__(self, row_text):
                                        super().__init__(QEvent.User)
                                        self.row_text = row_text
                                total_rows = getattr(self, 'total_data_rows', 0)
                                QCoreApplication.postEvent(self, UpdateRowEvent(f"执行行：{self.data_counter}/{total_rows}"))
                                
                                # 检查数据是否消耗完毕
                                if not self.data_list:
                                    # 数据已消耗完毕，在主线程中显示提示信息
                                    class DataCompleteEvent(QEvent):
                                        def __init__(self):
                                            super().__init__(QEvent.User)
                                            self.data_complete = True
                                    QCoreApplication.postEvent(self, DataCompleteEvent())
                                    # 停止执行
                                    self.running = False
                                    # 提前结束循环
                                    break
                    finally:
                        # 确保线程结束后更新状态
                        if self.running:
                            self.running = False
                        # 直接在主线程中更新按钮状态和播放提示音
                        QCoreApplication.postEvent(self, QEvent(QEvent.User))
                        # 延迟一点时间确保事件被处理
                        time.sleep(0.1)
                        # 重置线程对象
                        self.execution_thread = None
                
                self.execution_thread = threading.Thread(target=execute_count)
                self.execution_thread.daemon = True
                self.execution_thread.start()
            elif exec_mode == 'line_by_line':
                # 逐行模式：初始化状态，启用"下一行"按钮
                self.next_line_btn.setEnabled(True)
                self.pause_btn.setEnabled(True)
                self.pause_btn.setText("暂停")
                self.paused = False
                self.start_btn.setText("停止执行")
                logger.info("逐行模式已启动，请点击'下一行'按钮执行每一行数据")
            else:
                interval = int(self.interval_entry.text())
                
                def execute_interval() -> None:
                    try:
                        self._execution_total = None  # interval 模式无限循环，无固定总次数
                        interval_round = 0
                        while self.running:
                            interval_round += 1
                            self._execution_round = interval_round
                            # 循环开始时清空捕获内容和剪贴板，防止数据串扰
                            if hasattr(self, 'clear_capture_content'):
                                # 通过事件发送到主线程执行，避免线程安全问题
                                class ClearCaptureEvent(QEvent):
                                    def __init__(self):
                                        super().__init__(QEvent.User)
                                        self.clear_capture = True
                                QCoreApplication.postEvent(self, ClearCaptureEvent())
                            
                            # 检查是否还有数据行
                            if hasattr(self, 'data_list') and not self.data_list:
                                # 数据已消耗完毕，停止执行
                                # 在主线程中显示提示信息
                                class DataCompleteEvent(QEvent):
                                    def __init__(self):
                                        super().__init__(QEvent.User)
                                        self.data_complete = True
                                QCoreApplication.postEvent(self, DataCompleteEvent())
                                # 停止执行
                                self.running = False
                                break
                            # 检查是否有数据加载
                            has_data = hasattr(self, 'data_list') and self.data_list
                            
                            # 每次执行步骤前处理数据行
                            if has_data:
                                # 检查数据是否消耗完毕
                                if not self.data_list:
                                    # 数据已消耗完毕，停止执行
                                    # 在主线程中显示提示信息
                                    class DataCompleteEvent(QEvent):
                                        def __init__(self):
                                            super().__init__(QEvent.User)
                                            self.data_complete = True
                                    QCoreApplication.postEvent(self, DataCompleteEvent())
                                    # 停止执行
                                    self.running = False
                                    break
                                
                                # 执行步骤（使用当前数据行）
                                self.execute_steps()
                                
                                # 检查是否在执行过程中被停止
                                if not self.running:
                                    break
                                
                                # 移除已使用的数据行
                                self.data_list.pop(0)
                                
                                # 递增数据计数器
                                self.data_counter += 1
                                
                                # 更新当前执行行显示
                                class UpdateRowEvent(QEvent):
                                    def __init__(self, row_text):
                                        super().__init__(QEvent.User)
                                        self.row_text = row_text
                                total_rows = getattr(self, 'total_data_rows', 0)
                                QCoreApplication.postEvent(self, UpdateRowEvent(f"执行行：{self.data_counter}/{total_rows}"))
                                
                                # 检查数据是否消耗完毕
                                if not self.data_list:
                                    # 数据已消耗完毕，在主线程中显示提示信息
                                    class DataCompleteEvent(QEvent):
                                        def __init__(self):
                                            super().__init__(QEvent.User)
                                            self.data_complete = True
                                    QCoreApplication.postEvent(self, DataCompleteEvent())
                                    # 停止执行
                                    self.running = False
                                    break
                            else:
                                # 没有数据，直接执行步骤
                                self.execute_steps()
                                
                                # 检查是否在执行过程中被停止
                                if not self.running:
                                    break
                            if self.running:
                                self._interruptible_sleep(interval / 1000)
                    finally:
                        # 确保线程结束后更新状态
                        if self.running:
                            self.running = False
                        # 直接在主线程中更新按钮状态和播放提示音
                        QCoreApplication.postEvent(self, QEvent(QEvent.User))
                        # 延迟一点时间确保事件被处理
                        time.sleep(0.1)
                        # 重置线程对象
                        self.execution_thread = None
                
                self.execution_thread = threading.Thread(target=execute_interval)
                self.execution_thread.daemon = True
                self.execution_thread.start()
    
    def execute_next_line(self) -> None:
        """执行下一行数据（用于逐行模式）"""
        if not hasattr(self, 'data_list') or not self.data_list:
            QMessageBox.warning(self, "警告", "没有更多数据行可执行")
            return
        
        # 检查是否在执行过程中被停止
        if not self.running:
            QMessageBox.information(self, "提示", "执行已停止")
            return
        
        # 执行当前行的步骤
        self.execute_steps()
        
        # 检查是否在执行过程中被停止
        if not self.running:
            return
        
        # 移除已使用的数据行
        self.data_list.pop(0)
        
        # 递增数据计数器
        self.data_counter += 1
        
        # 更新当前执行行显示
        total_rows = getattr(self, 'total_data_rows', 0)
        self.current_row_label.setText(f"执行行：{self.data_counter}/{total_rows}")
        
        # 检查数据是否消耗完毕
        if not self.data_list:
            QMessageBox.information(self, "提示", "所有数据行已执行完毕")
            self.running = False
            self.start_btn.setText("开始执行")
            self.pause_btn.setEnabled(False)
            self.pause_btn.setText("暂停")
            self.paused = False
            self.next_line_btn.setEnabled(False)

    def _interruptible_sleep(self, seconds: float) -> None:
        """可被暂停/停止中断的 sleep。
        
        每 0.1 秒检查一次状态：
        - 停止：立即返回（self.running 变 False）
        - 暂停：阻塞在 while self.paused 直到用户继续
        """
        chunk = 0.1
        remaining = float(seconds)
        while remaining > 0 and self.running:
            step = min(chunk, remaining)
            time.sleep(step)
            # 处理暂停：暂停时阻塞在这里直到用户继续或停止
            while self.paused and self.running:
                time.sleep(0.1)
            remaining -= step

    def toggle_pause(self) -> None:
        """切换暂停/继续状态（pause_btn 点击槽）"""
        if not self.running:
            return
        self.paused = not self.paused
        if self.paused:
            self.pause_btn.setText("继续")
            self.start_btn.setText("停止执行")
            self._flash_status("⏸ 执行已暂停，点击继续或暂停按钮恢复", "warning", duration=8000)
            logger.info("执行已暂停")
        else:
            self.pause_btn.setText("暂停")
            self.start_btn.setText("停止执行")
            self._flash_status("▶ 继续执行", "info")
            logger.info("执行继续")
    
    def eventFilter(self, obj: Any, event: QEvent) -> bool:
        """事件过滤器，用于检测组合键和热键"""
        if event.type() == event.MouseButtonPress:
            # 当点击获取鼠标位置快捷键输入框时，将其设置为可编辑状态
            if obj == self.get_pos_hotkey_entry:
                # 设置为可编辑状态，恢复输入框样式
                obj.setReadOnly(False)
                obj.setStyleSheet("")  # 清空样式，使用默认输入框样式
                # 使用QTimer确保在事件处理完成后再选中文本
                QTimer.singleShot(0, lambda: obj.selectAll())
                return True
        elif event.type() == event.MouseButtonRelease:
            # 当鼠标释放时，恢复为只读状态，样式像标签
            if obj == self.get_pos_hotkey_entry:
                # 使用QTimer确保在事件处理完成后再恢复样式
                QTimer.singleShot(0, lambda: self._reset_get_pos_hotkey_style())
                return True
        elif event.type() == event.KeyPress:
            if obj == self.key_entry:
                # 处理键盘按键输入框的按键拾取
                key = event.key()
                
                # 特殊处理Tab键
                if key == Qt.Key_Tab:
                    obj.setText("Tab")
                    return True
                
                # 特殊处理所有按键，包括修饰键、功能键、数字键盘按键等
                special_keys = {
                    # 修饰键
                    Qt.Key_Control: "Ctrl",
                    Qt.Key_Alt: "Alt",
                    Qt.Key_Shift: "Shift",
                    Qt.Key_Meta: "Win",
                    
                    # 基本导航键
                    Qt.Key_Enter: "Enter",
                    Qt.Key_Return: "Return",
                    Qt.Key_Space: "Space",
                    
                    # 方向键
                    Qt.Key_Up: "Up",
                    Qt.Key_Down: "Down",
                    Qt.Key_Left: "Left",
                    Qt.Key_Right: "Right",
                    
                    # 页面滚动键
                    Qt.Key_Home: "Home",
                    Qt.Key_End: "End",
                    Qt.Key_PageUp: "PageUp",
                    Qt.Key_PageDown: "PageDown",
                    
                    # 功能键
                    Qt.Key_Escape: "Escape",
                    Qt.Key_Backspace: "Backspace",
                    Qt.Key_Delete: "Delete",
                    Qt.Key_Insert: "Insert",
                    Qt.Key_Pause: "Pause",
                    Qt.Key_Print: "PrintScreen",
                    Qt.Key_ScrollLock: "ScrollLock",
                    Qt.Key_CapsLock: "CapsLock",
                    Qt.Key_NumLock: "NumLock",
                    
                    # 功能键 F1-F12
                    Qt.Key_F1: "F1",
                    Qt.Key_F2: "F2",
                    Qt.Key_F3: "F3",
                    Qt.Key_F4: "F4",
                    Qt.Key_F5: "F5",
                    Qt.Key_F6: "F6",
                    Qt.Key_F7: "F7",
                    Qt.Key_F8: "F8",
                    Qt.Key_F9: "F9",
                    Qt.Key_F10: "F10",
                    Qt.Key_F11: "F11",
                    Qt.Key_F12: "F12",
                    
                    # 数字键盘按键
                    Qt.Key_0: "0",
                    Qt.Key_1: "1",
                    Qt.Key_2: "2",
                    Qt.Key_3: "3",
                    Qt.Key_4: "4",
                    Qt.Key_5: "5",
                    Qt.Key_6: "6",
                    Qt.Key_7: "7",
                    Qt.Key_8: "8",
                    Qt.Key_9: "9",
                    Qt.Key_Asterisk: "NumMultiply",
                    Qt.Key_Plus: "NumAdd",
                    Qt.Key_Minus: "NumSubtract",
                    Qt.Key_Slash: "NumDivide",
                    Qt.Key_Period: "NumDecimal",
                    Qt.Key_NumLock: "NumLock",
                    Qt.Key_Return: "NumEnter",
                    
                    # 标点符号键
                    Qt.Key_Comma: ",",
                    Qt.Key_Period: ".",
                    Qt.Key_Semicolon: ";",
                    Qt.Key_Colon: ":",
                    Qt.Key_Apostrophe: "'",
                    Qt.Key_QuoteDbl: '"',
                    Qt.Key_Slash: "/",
                    Qt.Key_Backslash: "\\",
                    Qt.Key_BracketLeft: "[",
                    Qt.Key_BracketRight: "]",
                    Qt.Key_BraceLeft: "{",
                    Qt.Key_BraceRight: "}",
                    Qt.Key_Equal: "=",
                    Qt.Key_Minus: "-",
                    Qt.Key_Plus: "+",
                    Qt.Key_Question: "?",
                    Qt.Key_Exclam: "!",
                    Qt.Key_At: "@",
                    Qt.Key_NumberSign: "#",
                    Qt.Key_Dollar: "$",
                    Qt.Key_Percent: "%",
                    Qt.Key_Ampersand: "&",
                    Qt.Key_Asterisk: "*",
                    Qt.Key_ParenLeft: "(",
                    Qt.Key_ParenRight: ")",
                    Qt.Key_Underscore: "_",
                    Qt.Key_Plus: "+",
                    Qt.Key_QuoteLeft: "`",
                    Qt.Key_Return: "Enter",
                    Qt.Key_Enter: "Enter",
                    Qt.Key_Up: "Up",
                    Qt.Key_Down: "Down",
                    Qt.Key_Left: "Left",
                    Qt.Key_Right: "Right"
                }
                
                if key in special_keys:
                    key_text = special_keys[key]
                else:
                    # 处理普通字母键和其他未映射的按键
                    key_text = QKeySequence(key).toString()
                
                if key_text:
                    obj.setText(key_text)
                return True
            elif obj == self.get_pos_hotkey_entry:
                # 处理获取鼠标位置快捷键输入框的按键拾取
                key = event.key()
                # 过滤掉修饰键
                modifier_keys = [Qt.Key_Control, Qt.Key_Alt, Qt.Key_Shift, Qt.Key_Meta]
                if key not in modifier_keys:
                    key_text = QKeySequence(key).toString()
                    if key_text:
                        obj.setText(key_text)
                        # 输入完成后，恢复为只读状态，样式像标签
                        QTimer.singleShot(0, lambda: self._reset_get_pos_hotkey_style())
                return True
            elif obj == self.hotkey_entry or obj == self.start_btn_entry or obj == self.next_line_entry:
                # 处理组合键和热键输入
                # 特殊处理Ctrl+Space组合
                if (event.modifiers() & Qt.ControlModifier) and event.key() == Qt.Key_Space:
                    obj.setText("Ctrl + Space")
                elif event.key() not in [Qt.Key_Control, Qt.Key_Alt, Qt.Key_Shift, Qt.Key_Meta]:
                    # 对于其他键，使用常规处理
                    # 构建按下的键列表
                    pressed_keys = []
                    
                    # 添加修饰键
                    if event.modifiers() & Qt.ControlModifier:
                        pressed_keys.append("Ctrl")
                    if event.modifiers() & Qt.AltModifier:
                        pressed_keys.append("Alt")
                    if event.modifiers() & Qt.ShiftModifier:
                        pressed_keys.append("Shift")
                    if event.modifiers() & Qt.MetaModifier:
                        pressed_keys.append("Win")
                    
                    # 添加非修饰键
                    if event.key() == Qt.Key_Space:
                        pressed_keys.append("Space")
                    else:
                        key_text = QKeySequence(event.key()).toString()
                        if key_text:
                            pressed_keys.append(key_text)
                    
                    if pressed_keys:
                        hotkey_text = " + ".join(pressed_keys)
                        obj.setText(hotkey_text)
                return True
        return super().eventFilter(obj, event)
    
    def _reset_get_pos_hotkey_style(self) -> None:
        """重置获取鼠标位置快捷键输入框的样式，恢复为标签样式"""
        if hasattr(self, 'get_pos_hotkey_entry'):
            self.get_pos_hotkey_entry.setReadOnly(True)
            self.get_pos_hotkey_entry.setStyleSheet(
                "QLineEdit:read-only {"
                "    background-color: transparent;"
                "    border: none;"
                "    color: black;"
                "    font: normal;"
                "}"
            )
    
    def create_menu_bar(self) -> None:
        """创建菜单栏"""
        # 创建菜单栏
        self.menu_bar = self.menuBar()
    
    def _flash_status(self, text: str, kind: str = 'success', duration: int = 3000) -> None:
        """在执行进度标签上临时显示一条状态提示，若干毫秒后自动恢复。

        Args:
            text: 要显示的提示文本
            kind: 'success'（蓝绿色）/ 'error'（红橙色）/ 'info'（灰蓝色）
            duration: 毫秒，默认 3 秒
        """
        if not hasattr(self, 'execution_progress_label'):
            return

        # 颜色映射
        style_map = {
            'success': '''QLabel {
                background-color: #e8f5e9;
                border: 2px solid #17a2b8;
                border-radius: 4px;
                padding: 5px;
                font-size: 9pt;
                font-weight: bold;
                color: #17a2b8;
            }''',
            'error': '''QLabel {
                background-color: #fdecea;
                border: 2px solid #e74c3c;
                border-radius: 4px;
                padding: 5px;
                font-size: 9pt;
                font-weight: bold;
                color: #c0392b;
            }''',
            'info': '''QLabel {
                background-color: #f0f4f8;
                border: 2px solid #6c757d;
                border-radius: 4px;
                padding: 5px;
                font-size: 9pt;
                font-weight: bold;
                color: #495057;
            }''',
        }
        # 默认样式（执行进度：未开始 的样式）
        default_style = '''QLabel {
                background-color: #f8f9fa;
                border: 2px solid #28a745;
                border-radius: 4px;
                padding: 5px;
                font-size: 9pt;
                font-weight: bold;
                color: #28a745;
            }'''

        self.execution_progress_label.setText(text)
        self.execution_progress_label.setStyleSheet(style_map.get(kind, style_map['info']))

        # 用 QTimer 延迟恢复默认状态（单次 shot；如果有新的 flash 会被下次覆盖，不冲突）
        QTimer.singleShot(duration, lambda: (
            self.execution_progress_label.setText("执行进度：未开始"),
            self.execution_progress_label.setStyleSheet(default_style),
        ))

    def show_message(self, title, message, icon=QMessageBox.NoIcon):
        """显示消息框，默认不显示图标"""
        msg_box = QMessageBox(self)
        msg_box.setWindowTitle(title)
        msg_box.setText(message)
        msg_box.setIcon(icon)
        msg_box.addButton(QMessageBox.Ok)
        msg_box.exec_()
    
    def show_question(self, title, message):
        """显示确认消息框，默认不显示图标"""
        msg_box = QMessageBox(self)
        msg_box.setWindowTitle(title)
        msg_box.setText(message)
        msg_box.setIcon(QMessageBox.NoIcon)
        msg_box.addButton(QMessageBox.Yes)
        msg_box.addButton(QMessageBox.No)
        msg_box.setDefaultButton(QMessageBox.No)
        return msg_box.exec_() == QMessageBox.Yes
    
    def load_locked_schemes(self):
        """加载锁定方案状态"""
        locked_schemes_file = os.path.join(self.schemes_dir, "locked_schemes.json")
        if os.path.exists(locked_schemes_file):
            try:
                with open(locked_schemes_file, 'r', encoding='utf-8') as f:
                    locked_schemes = json.load(f)
                    if isinstance(locked_schemes, list):
                        self.locked_schemes = set(locked_schemes)
            except Exception as e:
                print(f"加载锁定方案状态失败: {str(e)}")
    
    def save_locked_schemes(self):
        """保存锁定方案状态"""
        locked_schemes_file = os.path.join(self.schemes_dir, "locked_schemes.json")
        try:
            with open(locked_schemes_file, 'w', encoding='utf-8') as f:
                json.dump(list(self.locked_schemes), f, ensure_ascii=False, indent=2)
        except Exception as e:
            print(f"保存锁定方案状态失败: {str(e)}")
    
    def show_scheme_context_menu(self, position):
        """显示方案下拉框的上下文菜单"""
        menu = QMenu()
        
        # 获取当前选中的方案
        current_scheme = self.scheme_combobox.currentText()
        
        if current_scheme:
            # 根据方案是否被锁定，添加不同的菜单项
            if current_scheme in self.locked_schemes:
                unlock_action = menu.addAction("解锁")
                unlock_action.triggered.connect(lambda: self.toggle_scheme_lock(current_scheme))
            else:
                lock_action = menu.addAction("锁定")
                lock_action.triggered.connect(lambda: self.toggle_scheme_lock(current_scheme))
            
            menu.exec_(self.scheme_combobox.mapToGlobal(position))
    
    def toggle_scheme_lock(self, scheme_name):
        """切换方案的锁定状态"""
        if scheme_name in self.locked_schemes:
            # 解锁方案
            self.locked_schemes.remove(scheme_name)
        else:
            # 锁定方案
            self.locked_schemes.add(scheme_name)
        
        # 保存锁定状态
        self.save_locked_schemes()
        # 更新方案列表，以显示红色字体
        self.update_scheme_list()
    
    def on_scheme_changed(self, index):
        """处理方案选择变化，更新显示样式，并在 script_combobox 变化时自动加载脚本"""
        if index >= 0:
            # 确定是哪个下拉框触发了变化
            sender = self.sender()
            
            if sender == self.scheme_combobox:
                # 方案选择框触发的变化
                current_scheme = self.scheme_combobox.itemText(index)
                # 同步脚本选择框的选中项
                script_index = self.script_combobox.findText(current_scheme)
                if script_index >= 0:
                    self.script_combobox.setCurrentIndex(script_index)
                # 更新方案选择框的显示样式
                if current_scheme in self.locked_schemes:
                    self.scheme_combobox.setStyleSheet("QComboBox { color: red; }")
                else:
                    self.scheme_combobox.setStyleSheet("")
                # 更新脚本选择框的显示样式
                if current_scheme in self.locked_schemes:
                    self.script_combobox.setStyleSheet("QComboBox { color: red; }")
                else:
                    self.script_combobox.setStyleSheet("")
            elif sender == self.script_combobox:
                # 脚本选择框触发的变化
                current_scheme = self.script_combobox.itemText(index)
                # 同步方案选择框的选中项
                scheme_index = self.scheme_combobox.findText(current_scheme)
                if scheme_index >= 0:
                    self.scheme_combobox.setCurrentIndex(scheme_index)
                # 更新脚本选择框的显示样式
                if current_scheme in self.locked_schemes:
                    self.script_combobox.setStyleSheet("QComboBox { color: red; }")
                else:
                    self.script_combobox.setStyleSheet("")
                # 更新方案选择框的显示样式
                if current_scheme in self.locked_schemes:
                    self.scheme_combobox.setStyleSheet("QComboBox { color: red; }")
                else:
                    self.scheme_combobox.setStyleSheet("")

                # —— 自动加载脚本：script_combobox 切换后立即把对应方案加载到左侧脚本区域 ——
                # guard 防止互相同步链路中重复触发
                if not self._scheme_load_guard:
                    self._scheme_load_guard = True
                    try:
                        self.use_scheme()
                    finally:
                        self._scheme_load_guard = False
    
    def on_tab_clicked(self, index: int) -> None:
        """处理tab点击事件"""
        # 切换到录制 tab 时刷新左侧代码预览区和步骤计数
        if hasattr(self, 'recorder_tab') and index == self.tab_widget.indexOf(self.recorder_tab):
            self.update_code_text()
            self.rec_steps_label.setText(f"步骤：{len(self.steps)}")
    
    def show_usage_instructions(self) -> None:
        """显示使用说明"""
        # 创建使用说明对话框
        usage_dialog = QDialog(self)
        usage_dialog.setWindowTitle("使用说明")
        usage_dialog.setGeometry(200, 200, 800, 600)
        usage_dialog.setMinimumSize(600, 500)
        
        # 创建布局
        layout = QVBoxLayout(usage_dialog)
        
        # 创建文本编辑框显示使用说明
        usage_text = QTextEdit()
        usage_text.setReadOnly(True)
        usage_text.setWordWrapMode(QTextOption.WordWrap)
        usage_text.setFont(QFont("SimHei", 10))
        # 设置与代码执行区域相同的淡蓝色背景色
        usage_text.setStyleSheet('''
            QTextEdit {
                background-color: #d1e7ff;
                font-family: "SimHei", sans-serif;
                font-size: 10pt;
                color: #333333;
                border: 1px solid #ced4da;
                border-radius: 4px;
                padding: 4px;
            }
        ''')
        
        # 编写详细的使用说明
        instructions = """
# 鼠标键盘自动化使用说明(by:Wxun)

## 一、基本介绍

鼠标键盘自动化是一款功能强大的自动化工具，可以帮助您录制和执行鼠标移动、点击、键盘按键等操作，适用于需要重复操作的场景，如数据录入、表单填写、游戏操作等。

## 二、界面布局

### 1. 执行代码区域
- **执行进度显示**：代码框顶部显示实时执行进度，包括当前执行行号、总行数、执行百分比和步骤类型
  - 未开始：绿色边框，显示"执行进度：未开始"
  - 准备开始：黄色边框，显示"执行进度：准备开始..."
  - 执行中：绿色边框，显示"执行进度：第 X/Y 行 (Z%) - [步骤类型]"
  - 已完成：浅绿色背景，显示"执行进度：已完成 ✓"
- **代码行高亮**：执行过程中当前正在执行的代码行会以黄色背景高亮显示，并在行首显示箭头符号（►）
- **自动滚动**：执行时代码区域会自动滚动，确保当前执行行始终在可视区域内
- 左侧显示执行代码，记录您添加的所有操作步骤
- 支持右键菜单进行行操作（删除、上移、下移、编辑）
- 单击代码行可选中整行

### 2. 操作步骤区域
- **方案管理**：保存、加载、删除操作方案，支持方案锁定功能
- **获取鼠标位置**：点击快捷键（默认Pause）获取当前鼠标位置
- **鼠标移动**：设置鼠标移动到指定坐标，可选择是否点击
- **鼠标按键**：设置鼠标点击类型（单击、双击、按下、放开）
- **循环执行**：设置循环开始和结束，可指定循环次数
- **键盘按键**：设置键盘按键操作（单击、按住、松开）
- **等待时间**：设置等待时间，可选择自动添加
- **组合按键**：设置组合键操作（如Ctrl+C、Alt+Tab等）
- **输入文本**：设置输入的文本内容，支持剪贴板模式输入
- **置剪切板**：在数据模式下，将指定列的数据复制到剪贴板
- **加载截图**：加载并匹配指定的截图，自动移动鼠标到截图位置

### 3. 剪贴板捕获区域
- **循环控制**：开始/停止监控剪贴板，重置/清空捕获内容
- **捕获内容**：显示当前捕获的剪贴板内容列表
- **模板编辑**：编辑拼接模板，支持预设模板和自定义模板
- **实时预览**：实时显示拼接后的文本效果
- **占位符**：根据捕获内容数量动态生成占位符按钮
- **清空剪贴板**：点击清空按钮时同时清空剪贴板内容

### 3. 执行方式区域
- **脚本选择**：选择脚本方案时自动加载到左侧编辑区（无需手动点"加载"按钮）
- **模式选择**：切换普通/数据模式，数据模式专属控件（置剪切板整行、逐行执行方式、下一行按钮）会自动隐藏/显示
- **热键设置**：设置启动/停止执行的热键（默认F10）
- **执行模式**：普通模式显示「间隔时间」「执行次数」两项；数据模式额外显示「逐行」选项
- **开始/暂停/停止三态**：
  - 空闲时显示「开始执行」
  - 执行中显示「暂停」按钮（变「继续」可恢复）和「停止执行」按钮
  - 暂停时所有 sleep 立即中断并阻塞在当前步骤，点继续后从暂停位置恢复
  - 停止时立即退出，当前被 sleep 阻塞的等待会立刻终止
- **使用说明**：执行方式 tab 右下角有 📖「使用说明」按钮，点击弹出对话框
- **置顶**：将窗口保持在其他窗口之上

## 三、使用方法

### 1. 普通模式使用

#### 1.1 添加操作步骤
1. 点击各个功能区域的"加入"按钮添加操作步骤
2. 可选择"插入模式"在指定位置插入步骤
3. 等待时间可选择"自动"，在添加其他操作时自动添加等待时间

#### 1.2 执行操作
1. 设置执行模式（间隔执行或执行次数）
2. 点击"开始执行"按钮或按热键（默认F10）启动执行
3. **暂停/继续**：执行中点击"暂停"按钮暂停（按钮变"继续"），再点继续；暂停期间步骤会阻塞在当前位置
4. **停止执行**：再次点击"停止执行"按钮或按热键立即停止
5. **状态条提示**：左上状态条会实时显示"执行成功 ✓"、"暂停 ⏸"、"错误 ✗"等提示，无需弹窗打断操作
6. **执行前清空**：执行开始时会自动清空捕获内容和剪贴板，防止数据串扰
7. **中文自动处理**：输入文本步骤里的中文字符会自动走「剪贴板复制 + Ctrl+V 粘贴」路径，确保中文能正确打到目标应用中

#### 1.3 管理方案
1. 在"方案"下拉框中选择方案编号
2. 点击"更新"按钮保存当前操作步骤
3. 点击"保存"按钮将当前操作步骤保存为新方案
4. 点击"加载"按钮加载已保存的方案
5. 点击"删除"按钮删除当前方案
6. **锁定方案**：右键点击方案名，选择"锁定"，防止误操作
7. **解锁方案**：右键点击红色的锁定方案名，选择"解锁"

### 2. 数据模式使用

#### 2.1 加载数据
1. 切换到"数据模式"
2. 点击"加载数据"按钮选择Excel文件
3. 数据加载成功后会自动切换到数据模式并更新剪切板选项

#### 2.2 查看数据
1. 点击"展示数据"按钮查看已加载的Excel数据
2. 数据会以表格形式显示，包含原始Excel标题

#### 2.3 置剪切板操作
1. 在"置剪切板"下拉框中选择要复制的列（A、B、C等）
2. 在"行"下拉框中选择要复制的行
3. 可选择"自动"，自动添加等待时间和Ctrl+V粘贴操作
4. 点击"加入"按钮添加置剪切板步骤

#### 3.0 执行操作
1. 点击"开始执行"按钮或按热键启动执行
2. 每次执行会消耗一行数据，自动切换到下一行
3. 执行过程中会显示当前执行行号
4. 所有数据执行完成后会显示提示信息

### 3. 截图功能使用

#### 3.1 截取屏幕
1. 点击"截图"按钮
2. 鼠标会变成十字光标，按住左键拖动选择截图区域
3. 松开左键确认截图区域
4. 在弹出的对话框中输入截图文件名
5. 点击"确定"保存截图

#### 3.2 加载截图
1. 在"加载截图"下拉框中选择已保存的截图
2. 点击"加入"按钮添加加载截图步骤
3. 执行时会自动在屏幕上查找匹配的截图，并移动鼠标到截图中心位置

## 四、高级功能

### 1. 循环操作
- 使用"循环执行"的"开始"和"结束"步骤创建循环
- 可指定循环次数，实现重复执行一组操作
- 支持嵌套循环（注意：请确保循环有对应的结束步骤）

### 2. 组合按键
- 在"组合按键"输入框中输入组合键（如Ctrl+C）
- 支持多键组合，使用"+"连接
- 点击"清除"按钮可快速添加Ctrl+A+Backspace操作，用于清空输入框内容

### 3. 鼠标位置快捷键
- 点击"获取鼠标位置快捷键"输入框修改快捷键
- 按下修改后的快捷键获取当前鼠标位置
- 鼠标位置会实时显示在输入框中

### 4. 置顶窗口
- 点击"置顶"按钮将窗口保持在其他窗口之上
- 再次点击"取消置顶"按钮取消置顶

### 5. 方案锁定功能
- **锁定方案**：右键点击方案名，选择"锁定"
- **锁定效果**：锁定的方案显示为红色，无法保存或删除
- **解锁方案**：右键点击红色的锁定方案名，选择"解锁"
- **持久化**：锁定状态会自动保存，重启应用后保持不变

### 6. 插入模式
- 点击"插入模式"按钮启用插入模式（按钮会变为绿色）
- 在代码区域选择要插入的位置
- 添加操作步骤时会插入到选中位置，而不是追加到末尾
- 再次点击"插入模式"按钮关闭插入模式

### 7. 代码编辑功能
- 在代码区域右键点击选中的行
- 选择"编辑"选项打开编辑对话框
- 修改步骤文本后点击"确定"保存更改
- 支持修改所有类型的操作步骤

### 8. 剪贴板捕获功能
- **开始监控**：点击"开始监控"按钮开始捕获剪贴板内容
- **捕获内容**：每次复制内容到剪贴板时，会自动添加到捕获内容列表
- **拼接模板**：在模板编辑区域编辑拼接模板，支持{1}、{2}等占位符
- **实时预览**：模板编辑区域下方显示实时拼接效果
- **占位符按钮**：根据捕获内容数量自动生成占位符按钮，点击可插入到模板中
- **清空功能**：点击"清空"按钮清空捕获内容和剪贴板
- **重置功能**：点击"重置"按钮重置捕获状态

### 9. 输入文本剪贴板模式
- **启用剪贴板模式**：点击"剪切板"按钮启用剪贴板模式（按钮会变为红色）
- **添加步骤**：在剪贴板模式下点击"加入"按钮，会添加一个特殊的输入文本步骤
- **执行效果**：执行到该步骤时，会自动从剪贴板捕获页面获取拼接完成的文本并输入
- **优势**：使用剪贴板+粘贴方式输入，避免字符丢失问题

### 10. 宏录制功能
- **开始录制**：按 `Ctrl+Alt+F9` 全局快捷键开始录制，或点击「录制功能」tab 的"开始录制"按钮
- **暂停/继续**：录制中按 `F10` 暂停，再按一次继续；暂停期间不计入后续事件的延迟
- **停止录制**：按 `F11` 停止录制，录制结果自动追加到脚本末尾
- **录制参数（可配置）**：录制 tab 提供 4 个滑条调节录制精度，录前录中均可实时修改：
  - 🎯 **移动防抖(px)**：两次鼠标移动坐标变化小于此值视为抖动，不记录。默认 5px，范围 1~100
  - ⏱ **时间防抖(ms)**：两次鼠标移动间隔小于此值视为抖动，不记录。默认 200ms，范围 0~2000
  - ⌨ **字符合并(ms)**：可打印按键间隔超过此值时，把已缓冲的字符合并成一个 text step。默认 200ms
  - 👆 **双击判定(ms)**：两次同坐标同按键的 click 间隔小于此值自动合并为双击。默认 400ms
  - **↺ 恢复默认**：选项区右侧按钮一键还原四个参数
- **自动压缩**：密集鼠标移动自动按距离+时间双重阈值过滤，减少步骤数量
- **自动 wait 插入**：两次操作间隔超过设定阈值时自动插入 `wait` 步骤，保证回放节奏
- **智能事件识别**：自动合并连续字符为 text step、识别拖拽、合并双击、过滤≥3 个修饰键的误触组合
- **回放隔离**：程序回放自己生成的事件带有 injected 标记，录制时自动过滤，不会出现「回放被再次录制」的问题
- **鼠标侧键支持**：Windows 下安装 `pyWinhook` (`pip install pyWinhook`) 后，前进/后退侧键 (X1/X2) 可正常录制；未安装时优雅降级
- **左右手鼠标适配**：自动读取 Windows 注册表判断是否开启了「交换鼠标左右键」，录制/回放时自适应
- **录制状态提示**：录制时系统托盘气泡通知，暂停/停止有声音提示（Beep）
- **注意事项**：
  - 录制使用 `pynput` + `pyWinhook`(可选) 全局监听，需管理员权限才能在某些游戏中工作
  - 录制时关闭不必要的窗口，避免误操作被录进去
  - 建议先录制简单流程测试，再录复杂场景
  - 侧键录制需要额外安装 pyWinhook，默认未启用

### 11. 脚本区域多行操作（右键菜单）
- **拖选多行**：在脚本编辑区域按住鼠标左键拖动，可选中连续多行
- **点击行号选整行**：单击任意代码行，自动选中整行
- **右键菜单**：选中行后右键点击，显示以下操作：
  - ▶ **从第 N 行开始执行（共 M 步）**：从选中行开始跑到末尾，**调试利器**——不用每次从头跑
  - ✂ **剪切选中行（N 行）**：把选中行暂存到剪贴板并删除
  - 📋 **复制选中行（N 行）**：把选中行暂存到剪贴板
  - 📌 **粘贴到此处**：在右键点击行的上方插入剪贴板内容
  - ⬆ **上移 1 行（选中 N 行）**：选中行整体上移一行
  - ⬇ **下移 1 行（选中 N 行）**：选中行整体下移一行
  - 🗑 **删除选中行（N 行）**：删除所有选中行
  - ✏ **编辑选中行**：打开对话框编辑该行内容
  - 🔍 **高亮同类型步骤**：快速定位相同操作类型的所有行
- **调试执行的暂停/停止**：右键"从此处执行"启动的执行同样支持暂停、继续、停止按钮
- **循环栈从空开始**：从中间执行时不继承前面未闭合的循环——这是故意的，避免循环结束时找不到开始

### 12. 定时启动
- **开启定时**：在「执行方式」tab 底部勾选「定时启动」复选框
- **三种模式**：
  - **一次性**：指定某个具体日期 + 时间，到点触发一次后自动停止
  - **每天**：每天在指定时间自动执行
  - **每周**：每周在指定周几 + 时间自动执行
- **时间选择**：用时间选择器（HH:mm:ss）和日期选择器（带日历弹窗）设定触发时间
- **启动/取消**：点击「启动定时」按钮开始倒计时，按钮变成「取消定时」；再点即可取消
- **状态显示**：启动后状态栏实时显示倒计时（如"等待中，距下次执行还有 00:05:30"）
- **自动禁用参数**：启动定时后所有参数控件自动禁用，防止运行中被修改
- **声音提示**：触发时会有两声 Beep 提示音
- **前置检查**：启动定时前会检查脚本是否为空，空脚本会提示先录制或加载
- **触发后重置**：每天/每周模式触发执行完后，自动计算下次触发时间继续倒计时；一次性触发完自动停止

## 五、注意事项

1. 执行操作时请确保目标窗口处于活动状态
2. 数据模式下请确保Excel文件格式正确，且未被其他程序占用
3. 循环操作请确保有对应的结束步骤，避免无限循环
4. 执行复杂操作时建议适当添加等待时间，确保操作成功
5. 请谨慎使用循环执行，特别是设置较大的循环次数
6. 重要方案建议锁定，防止误操作导致方案丢失
7. 截图功能需要确保截图区域有明显的特征，便于识别匹配
8. 执行过程中请不要操作鼠标和键盘，以免干扰自动化执行
9. **剪贴板捕获注意事项**：开始监控前请确保剪贴板为空，避免捕获到无关内容
10. **输入文本剪贴板模式**：使用剪贴板模式时，请确保剪贴板捕获页面已经捕获并拼接好所需内容
11. **模板编辑**：编辑模板时请注意占位符的使用，确保占位符数量不超过捕获内容数量
12. **执行进度显示**：执行过程中可通过顶部进度条和代码高亮实时了解执行状态，如果步骤执行很快，高亮可能一闪而过
13. **性能优化**：执行进度更新会有轻微延迟（约10毫秒），这是为了确保UI流畅刷新，不影响实际执行效果

## 六、常见问题

### Q: 热键不生效怎么办？
A: 请检查是否有其他程序占用了该热键，或尝试修改为其他热键

### Q: 数据模式下无法加载Excel文件怎么办？
A: 请确保Excel文件未被其他程序占用，且格式正确。如果是首次使用数据模式，可能需要安装openpyxl库：`pip install openpyxl`

### Q: 执行操作时出错怎么办？
A: 请检查操作步骤是否正确，适当添加等待时间，确保目标窗口处于活动状态

### Q: 如何提高执行速度？
A: 减少等待时间，使用循环操作代替重复步骤，关闭不必要的程序

### Q: 无法保存或删除方案怎么办？
A: 检查方案是否被锁定（显示为红色），如果是请先解锁

### Q: 暂停按钮暂停住以后，停止按钮能立即退出吗？
A: 可以。暂停状态下点"停止执行"按钮会立刻从暂停阻塞中退出，所有等待中的 sleep 也会立即终止，不会有延迟

### Q: 为什么普通模式下看不到"下一行"按钮和"置剪切板"整行？
A: 这些是数据模式专属控件，切换到数据模式才会显示。加载 Excel 数据时程序会自动切到数据模式

### Q: 右键"从此处执行"时前面的循环会继承吗？
A: 不会。从中间执行时循环栈从空开始——如果选中行在某个"循环开始"内部，循环结束时会打 warning，但不会出错。建议从循环边界开始执行

### Q: 截图功能无法匹配到截图怎么办？
A: 请确保截图区域有明显的特征，且截图时没有包含动态变化的内容（如时间、光标等）

### Q: 编辑步骤后执行出错怎么办？
A: 请检查编辑后的步骤格式是否正确，确保保持原有的格式结构

### Q: 剪贴板捕获功能不工作怎么办？
A: 请检查是否已经点击了"开始监控"按钮，确保监控状态已启用

### Q: 输入文本剪贴板模式执行时没有输入内容怎么办？
A: 请确保剪贴板捕获页面已经捕获并拼接好所需内容，且模板格式正确

### Q: 模板编辑后实时预览没有更新怎么办？
A: 请检查模板格式是否正确，确保占位符使用正确的格式（如{1}、{2}等）

### Q: 执行进度显示不准确或不更新怎么办？
A: 这可能是因为步骤执行速度太快，高亮来不及显示。建议在关键步骤间添加适当的等待时间

### Q: 执行时代码区域没有自动滚动怎么办？
A: 确保代码框处于正常状态，没有被手动拖动滚动条。如果问题持续，尝试重启程序

## 七、更新日志

### v1.0.0
- 初始版本，支持基本的鼠标键盘操作
- 添加方案管理功能
- 支持循环执行

### v1.1.0
- 添加数据模式，支持Excel文件加载
- 添加置剪切板功能
- 支持数据消耗模式

### v1.2.0
- 添加自动等待时间功能
- 优化鼠标位置获取方式
- 添加窗口置顶功能

### v1.3.0
- 改进界面布局，使用Tab页显示
- 添加使用说明文档
- 优化热键设置界面

### v1.4.0
- 添加方案锁定功能，防止误操作
- 锁定的方案显示为红色字体
- 锁定状态持久化存储

### v1.5.0
- 添加截图功能，支持框选截图区域
- 添加加载并匹配截图功能
- 优化代码编辑功能

### v1.6.0
- 添加插入模式，支持在指定位置插入操作步骤
- 优化右键菜单功能，添加编辑选项
- 改进数据模式下的执行行显示

### v1.7.0
- 添加剪贴板捕获功能，支持监控和捕获剪贴板内容
- 实现模板编辑和实时预览功能，支持自定义拼接格式
- 添加输入文本剪贴板模式，使用剪贴板+粘贴方式输入
- 在执行方式页面添加脚本选择框，与方案管理功能一致
- 优化输入文本功能，解决字符丢失问题
- 执行前自动清空捕获内容和剪贴板，防止数据串扰
- 调整tab页面顺序，优先显示执行方式页面
- 将程序启动位置改为屏幕中心

### v1.8.0
- ✨ 新增执行进度实时显示功能
  - 代码框顶部显示执行进度标签，包含当前行号、总行数、执行百分比和步骤类型
  - 进度标签根据执行状态动态变化颜色（绿色、黄色、浅绿色）
- ✨ 新增代码行高亮功能
  - 执行过程中当前正在执行的代码行会以黄色背景高亮显示
  - 高亮行前显示箭头符号（►），更加醒目
  - 高亮文字使用绿色粗体，易于识别
- ✨ 新增自动滚动定位功能
  - 执行时代码区域自动滚动，确保当前执行行始终在可视区域
  - 智能定位到屏幕中间位置，提供最佳视觉体验
- 🎨 优化执行状态反馈
  - 执行完成后进度标签显示"已完成 ✓"
  - 停止执行时自动恢复初始状态
  - 执行前显示"准备开始..."提示
- ⚡ 性能优化
  - 采用事件驱动机制更新UI，确保线程安全
  - 使用QCoreApplication.postEvent进行跨线程通信
  - 添加适当延迟确保UI流畅刷新

### v3.0.0（当前版本）
- 🔧 录制引擎重构
  - 全局事件时间戳共享（鼠标键盘共用），pause/stop 自动重置，暂停期间不计入后续延迟
  - Injected 事件过滤：程序回放生成的事件自动标记并在录制时跳过，彻底解决「回放被再次录制」问题
  - 修饰键堆积（≥3 个修饰键同时按下）自动过滤，防止误触导致后续键盘事件被合并
- ⌨ 录制能力增强
  - 新增侧键 X1/X2（前进/后退）录制支持，Windows 下通过 pyWinhook 低级钩子捕获
  - 自动适配 Windows「交换鼠标左右键」注册表设置
- 🎛 UI 增强
  - 录制参数可配置：4 个滑块（移动防抖、时间防抖、字符合并、双击判定），录前录中实时生效
  - 一键恢复默认按钮
- 📦 打包优化：过滤冗余 PySide2 plugin 和 translation 文件，exe 体积减小

## 八、联系我们

如果您在使用过程中遇到问题，或有任何建议，请联系我们。
联系地址:无

---

感谢您使用鼠标键盘自动化！
        """
        
        # 设置使用说明内容
        usage_text.setPlainText(instructions)
        
        # 添加滚动条
        scroll_area = QScrollArea()
        scroll_area.setWidgetResizable(True)
        scroll_area.setWidget(usage_text)
        
        # 添加到布局
        layout.addWidget(scroll_area)
        
        # 添加关闭按钮
        button_box = QDialogButtonBox(QDialogButtonBox.Ok)
        button_box.accepted.connect(usage_dialog.accept)
        layout.addWidget(button_box)
        
        # 显示对话框
        usage_dialog.exec_()
    
    def _get_pressed_keys(self, event: QEvent) -> List[str]:
        """获取按下的键列表"""
        pressed_keys: List[str] = []
        
        # 处理修饰键
        modifiers = [
            (Qt.ControlModifier, "Ctrl"),
            (Qt.AltModifier, "Alt"),
            (Qt.ShiftModifier, "Shift"),
            (Qt.MetaModifier, "Win")
        ]
        
        for modifier, name in modifiers:
            if event.modifiers() & modifier:
                pressed_keys.append(name)
        
        # 获取按下的非修饰键
        key = event.key()
        modifier_keys = [Qt.Key_Control, Qt.Key_Alt, Qt.Key_Shift, Qt.Key_Meta]
        if key not in modifier_keys:
            # 特殊处理空格键
            if key == Qt.Key_Space:
                key_text = "Space"
            else:
                key_text = QKeySequence(key).toString()
            if key_text:
                pressed_keys.append(key_text)
        
        return pressed_keys
    
    def show_code_context_menu(self, position):
        """显示代码文本框的上下文菜单（支持多行剪切/复制/粘贴/移动/删除/从此处执行）"""
        menu = QMenu()
        has_sel = self.code_text.textCursor().hasSelection()

        if has_sel:
            range_ = self._get_selected_range()
            if range_:
                start_idx, end_idx = range_
                n_lines = end_idx - start_idx + 1
                is_single = (n_lines == 1)

                # —— 从此处执行（调试利器：从选中行开始跑到末尾）——
                run_act = menu.addAction(f"▶ 从第 {start_idx+1} 行开始执行（共 {len(self.steps) - start_idx} 步）")
                run_act.triggered.connect(lambda: self._execute_from_selected(start_idx))
                menu.addSeparator()

                # —— 剪切板操作 ——
                cut_act = menu.addAction(f"剪切 {n_lines} 行")
                cut_act.triggered.connect(self.cut_selected_lines)

                copy_act = menu.addAction(f"复制 {n_lines} 行")
                copy_act.triggered.connect(self.copy_selected_lines)

                menu.addSeparator()

                # —— 多行移动（替代旧的 move_line_up/down）——
                # 语义：把选中的 N 行当成一组，上移/下移 1 个位置
                # 菜单文字要消除歧义 — 不能让用户以为"上移 N 行"是移动 N 个位置
                up_act = menu.addAction(f"上移 1 行（选中 {n_lines} 行）")
                up_act.triggered.connect(lambda: self._move_range('up'))

                down_act = menu.addAction(f"下移 1 行（选中 {n_lines} 行）")
                down_act.triggered.connect(lambda: self._move_range('down'))

                menu.addSeparator()

                # —— 编辑（仅单行）——
                if is_single:
                    edit_act = menu.addAction("编辑")
                    edit_act.triggered.connect(self.edit_selected_line)
                    menu.addSeparator()

                # —— 删除 ——
                del_act = menu.addAction(f"删除 {n_lines} 行")
                del_act.triggered.connect(self.delete_selected_lines)

        # —— 粘贴（不管有没有选中都显示，灰态表示没缓存）——
        menu.addSeparator()
        paste_act = menu.addAction("粘贴到此处")
        paste_act.setEnabled(
            self._clipboard_steps is not None
            and len(self._clipboard_steps) > 0
        )
        paste_act.triggered.connect(self.paste_steps_here)

        menu.exec_(self.code_text.mapToGlobal(position))
    
    def move_line_up(self):
        """上移选中的行"""
        cursor = self.code_text.textCursor()
        if cursor.hasSelection():
            # 获取选中的文本
            selected_text = cursor.selectedText().strip()
            
            # 从选中的文本中提取行号
            if selected_text:
                # 提取行号部分
                line_number_str = selected_text.split('.', 1)[0].strip()
                if line_number_str.isdigit():
                    # 将行号转换为索引（行号从1开始，索引从0开始）
                    line_index = int(line_number_str) - 1
                    
                    # 只处理单行，且不是第一行
                    if line_index > 0 and line_index < len(self.steps):
                        # 交换位置
                        self.steps[line_index], self.steps[line_index - 1] = self.steps[line_index - 1], self.steps[line_index]
                        # 更新代码文本
                        self.update_code_text()
    
    def move_line_down(self):
        """下移选中的行"""
        cursor = self.code_text.textCursor()
        if cursor.hasSelection():
            # 获取选中的文本
            selected_text = cursor.selectedText().strip()
            
            # 从选中的文本中提取行号
            if selected_text:
                # 提取行号部分
                line_number_str = selected_text.split('.', 1)[0].strip()
                if line_number_str.isdigit():
                    # 将行号转换为索引（行号从1开始，索引从0开始）
                    line_index = int(line_number_str) - 1
                    
                    # 只处理单行，且不是最后一行
                    if line_index >= 0 and line_index < len(self.steps) - 1:
                        # 交换位置
                        self.steps[line_index], self.steps[line_index + 1] = self.steps[line_index + 1], self.steps[line_index]
                        # 更新代码文本
                        self.update_code_text()
    
    def delete_selected_line(self):
        """删除选中的行"""
        cursor = self.code_text.textCursor()
        if cursor.hasSelection():
            # 获取选中的文本
            selected_text = cursor.selectedText().strip()
            
            # 从选中的文本中提取行号
            if selected_text:
                # 提取行号部分
                line_number_str = selected_text.split('.', 1)[0].strip()
                if line_number_str.isdigit():
                    # 将行号转换为索引（行号从1开始，索引从0开始）
                    line_index = int(line_number_str) - 1
                    
                    # 从steps列表中删除对应的步骤
                    if 0 <= line_index < len(self.steps):
                        del self.steps[line_index]
                        
                        # 更新代码文本
                        self.update_code_text()

    # —— S1: 辅助方法 ——

    def _get_selected_range(self) -> Optional[Tuple[int, int]]:
        """
        返回 QTextEdit 选中的 steps 索引范围 (start_idx, end_idx)（含）。
        无选中时返回 None。跨 block 选中自动扩展到完整 block 边界。
        额外处理 selectionEnd 刚好落在下一个 block 开头的边界情况。
        """
        cursor = self.code_text.textCursor()
        if not cursor.hasSelection():
            return None

        doc = cursor.document()
        sel_start = cursor.selectionStart()
        sel_end = cursor.selectionEnd()
        start_block = doc.findBlock(sel_start)
        end_block = doc.findBlock(sel_end)
        start_idx = start_block.blockNumber()
        end_idx = end_block.blockNumber()

        # 边界修复：selectionEnd 刚好等于 end_block.position()
        # 说明用户只拖到了 end_block 的开头，实际上没有选中 end_block
        if sel_end == end_block.position() and end_idx > start_idx:
            end_idx -= 1

        max_idx = doc.blockCount() - 1
        start_idx = max(0, min(start_idx, max_idx))
        end_idx = max(start_idx, min(end_idx, max_idx))
        if not self.steps:
            return None
        start_idx = max(0, min(start_idx, len(self.steps) - 1))
        end_idx = max(start_idx, min(end_idx, len(self.steps) - 1))
        return (start_idx, end_idx)

    def _select_blocks(self, start_idx: int, end_idx: int) -> None:
        """
        在 update_code_text() 重建文档后，重新选中指定范围的 block。
        start_idx, end_idx 是 0-based 的 step 索引（对应 blockNumber）。
        """
        doc = self.code_text.document()
        n_blocks = doc.blockCount()
        if n_blocks == 0:
            return
        # clamp
        s = max(0, min(start_idx, n_blocks - 1))
        e = max(s, min(end_idx, n_blocks - 1))
        start_pos = doc.findBlockByNumber(s).position()
        if e + 1 < n_blocks:
            # 选到下一个 block 开头 → Qt 会自动选中到当前 block 末尾
            end_pos = doc.findBlockByNumber(e + 1).position()
        else:
            # 最后一个 block → 选到文档末尾
            end_pos = doc.end().position()
        cursor = self.code_text.textCursor()
        cursor.setPosition(start_pos)
        cursor.setPosition(end_pos, cursor.KeepAnchor)
        self.code_text.setTextCursor(cursor)

    # —— S2: 剪切多行 ——

    def cut_selected_lines(self):
        """剪切选中的多行到内部缓存"""
        range_ = self._get_selected_range()
        if not range_:
            return
        start_idx, end_idx = range_
        self._clipboard_steps = list(self.steps[start_idx:end_idx + 1])
        del self.steps[start_idx:end_idx + 1]
        self.update_code_text()

    # —— S3: 复制多行 ——

    def copy_selected_lines(self):
        """复制选中的多行到内部缓存（保留原位置）"""
        range_ = self._get_selected_range()
        if not range_:
            return
        start_idx, end_idx = range_
        self._clipboard_steps = list(self.steps[start_idx:end_idx + 1])

    # —— S4: 粘贴到光标位置 ——

    def paste_steps_here(self):
        """把缓存的步骤粘贴到光标所在行之后（即插入到光标所在 block 的下一行位置）"""
        if self._clipboard_steps is None or len(self._clipboard_steps) == 0:
            QMessageBox.information(self, "粘贴", "剪切板是空的")
            return
        cursor = self.code_text.textCursor()
        block = cursor.document().findBlock(cursor.position())
        # blockNumber 是 0-based 的行号
        # Python list slicing steps[target:target] = x 是插入到 target 之前
        # 我们想插入到"光标所在行之后"，所以需要 target = blockNumber + 1
        target_idx = block.blockNumber() + 1
        # clamp 到 [0, len(steps)] — +1 后超过 len(steps) 的部分就是 append
        target_idx = max(0, min(target_idx, len(self.steps)))
        # 深 copy（防止后续对缓存的意外修改影响已粘贴的 step）
        insert = [dict(s) for s in self._clipboard_steps]
        self.steps[target_idx:target_idx] = insert
        self.update_code_text()
        # 粘贴后选中刚粘贴的那几行
        n = len(insert)
        self._select_blocks(target_idx, target_idx + n - 1)

    # —— S5: 多行上移/下移 ——

    def _move_range(self, direction: str) -> bool:
        """
        把选中的多行整体上移或下移一行。
        direction: 'up' / 'down'
        返回 True 表示实际移动了，False 表示边界不动。
        移动后自动重新选中移动后的那几行，方便连续操作。
        """
        range_ = self._get_selected_range()
        if not range_:
            return False
        start_idx, end_idx = range_
        if direction == 'up':
            if start_idx <= 0:
                return False  # 到顶
            group = self.steps[start_idx:end_idx + 1]
            del self.steps[start_idx:end_idx + 1]
            self.steps[start_idx - 1:start_idx - 1] = group
            new_s, new_e = start_idx - 1, end_idx - 1
        else:  # down
            if end_idx >= len(self.steps) - 1:
                return False  # 到底
            group = self.steps[start_idx:end_idx + 1]
            del self.steps[start_idx:end_idx + 1]
            self.steps[start_idx + 1:start_idx + 1] = group
            new_s, new_e = start_idx + 1, end_idx + 1
        self.update_code_text()
        # 移动后重新选中那几行 — 方便连续上移/下移
        self._select_blocks(new_s, new_e)
        return True

    # —— S6: 多行删除（替代旧的 delete_selected_line）——

    def delete_selected_lines(self):
        """删除选中的多行，删除后选中原来位置的下一行"""
        range_ = self._get_selected_range()
        if not range_:
            return
        if not self.steps:
            return
        start_idx, end_idx = range_
        if start_idx > end_idx:
            start_idx, end_idx = end_idx, start_idx
        if start_idx < 0 or end_idx >= len(self.steps):
            return
        del self.steps[start_idx:end_idx + 1]
        self.update_code_text()
        # 删除后选中原来位置的那一行（如果还有的话）
        if self.steps:
            # 原来 start_idx 的位置现在是"被删除段的下一行"（因为 del 了）
            select_at = min(start_idx, len(self.steps) - 1)
            self._select_blocks(select_at, select_at)

    def edit_selected_line(self):
        """编辑选中的行"""
        cursor = self.code_text.textCursor()
        if cursor.hasSelection():
            # 获取选中的文本
            selected_text = cursor.selectedText().strip()
            
            # 从选中的文本中提取行号
            if selected_text:
                # 提取行号部分
                line_number_str = selected_text.split('.', 1)[0].strip()
                if line_number_str.isdigit():
                    # 将行号转换为索引（行号从1开始，索引从0开始）
                    line_index = int(line_number_str) - 1
                    
                    # 只处理单行编辑
                    if 0 <= line_index < len(self.steps):
                        # 获取当前步骤
                        step = self.steps[line_index]
                        
                        # 获取执行行的文本
                        current_line_text = selected_text
                        
                        # 创建编辑对话框
                        dialog = QDialog(self)
                        dialog.setWindowTitle("编辑步骤")
                        dialog.setGeometry(300, 300, 600, 200)
                        layout = QVBoxLayout(dialog)
                        
                        # 添加标签
                        label = QLabel("请编辑步骤文本：")
                        layout.addWidget(label)
                        
                        # 添加文本编辑框
                        text_edit = QTextEdit()
                        text_edit.setText(current_line_text)
                        # 设置为等宽字体
                        font = text_edit.font()
                        font.setFamily('Courier New')
                        text_edit.setFont(font)
                        layout.addWidget(text_edit)
                        
                        # 按钮布局
                        button_layout = QHBoxLayout()
                        ok_btn = QPushButton("确定")
                        cancel_btn = QPushButton("取消")
                        button_layout.addWidget(ok_btn)
                        button_layout.addWidget(cancel_btn)
                        layout.addLayout(button_layout)
                        
                        # 连接信号
                        def on_ok():
                            # 获取编辑后的文本
                            edited_text = text_edit.toPlainText().strip()
                            
                            # 校验文本是否正确
                            if self._validate_step_text(edited_text):
                                # 解析并更新步骤
                                if self._update_step_from_text(step, edited_text):
                                    # 更新代码文本
                                    self.update_code_text()
                                    dialog.accept()
                                else:
                                    QMessageBox.warning(self, "错误", "无法解析编辑后的文本，请检查格式")
                            else:
                                QMessageBox.warning(self, "错误", "编辑后的文本格式不正确，请检查")
                        
                        ok_btn.clicked.connect(on_ok)
                        cancel_btn.clicked.connect(dialog.reject)
                        
                        # 显示对话框
                        dialog.exec_()

    def _validate_step_text(self, text):
        """校验步骤文本格式是否正确"""
        # 检查文本是否为空
        if not text:
            return False
        
        # 检查文本是否包含方括号
        if '[' not in text or ']' not in text:
            return False
        
        # 检查文本是否包含逗号
        if ',' not in text:
            return False
        
        return True

    def _update_step_from_text(self, step, text):
        """从文本中解析并更新步骤"""
        try:
            # 移除序号部分
            if '.' in text:
                text = text.split('.', 1)[1].strip()
            
            # 提取步骤类型
            step_type_str = text.split('[')[1].split(']')[0].strip()
            
            # 提取参数部分
            params_part = text.split(']')[1].strip()
            # 移除开头的逗号
            if params_part.startswith(','):
                params_part = params_part[1:].strip()
            
            # 正确解析带引号的参数，处理引号内的逗号
            def parse_quoted_params(s):
                params = []
                current = []
                in_quote = False
                quote_just_closed = False
                for char in s:
                    if char == '"':
                        in_quote = not in_quote
                        quote_just_closed = not in_quote
                    elif char == ',' and not in_quote:
                        params.append(''.join(current))
                        current = []
                        quote_just_closed = False
                    else:
                        current.append(char)
                # 如果最后是在引号外且刚刚闭合引号，说明最后一个参数是空字符串
                if current or quote_just_closed:
                    params.append(''.join(current))
                # 清理参数，保留空参数
                return [p.strip().strip('"') for p in params]
            
            # 使用新的解析函数
            params = parse_quoted_params(params_part)
            
            # 根据步骤类型更新步骤
            step_type_map = {
                '鼠标移动': 'mouse_move',
                '鼠标按键': 'mouse_click',
                '键盘按键': 'key_press',
                '等待时间': 'wait',
                '组合按键': 'hotkey',
                '输入文本': 'text',
                '循环执行': 'loop',
                '置剪切板': 'clipboard'
            }
            
            step['type'] = step_type_map.get(step_type_str)
            
            if step['type'] == 'mouse_move':
                if len(params) >= 3:
                    step['x'] = int(params[0]) if params[0] else 0
                    step['y'] = int(params[1]) if params[1] else 0
                    step['click'] = params[2] != ''
                    step['click_type'] = params[2]
            elif step['type'] == 'mouse_click':
                if len(params) >= 2:
                    button_map = {'左键': 'left', '右键': 'right', '中键': 'middle'}
                    step['button'] = button_map.get(params[0], 'left')
                    step['click_type'] = params[1]
                    
                    # 如果是"按下放开"类型，解析方向和像素值
                    if params[1] == '按下放开' and len(params) >= 3:
                        direction_pixels = params[2]
                        if direction_pixels:
                            try:
                                # 分割方向和像素值，如"X,50"
                                direction_part, pixels_part = direction_pixels.split(',')
                                # 提取方向（X或Y）并转换为小写
                                direction = direction_part.strip().lower()
                                # 提取像素值并转换为整数
                                pixels = int(pixels_part.strip())
                                # 设置到步骤中
                                step['drag_direction'] = direction
                                step['drag_pixels'] = pixels
                            except ValueError:
                                # 像素值转换失败，使用默认值
                                pass
            elif step['type'] == 'key_press':
                if len(params) >= 2:
                    step['key_type'] = params[0]
                    step['key'] = params[1]
            elif step['type'] == 'wait':
                if len(params) >= 1:
                    step['time'] = int(params[0]) if params[0] else 0
            elif step['type'] == 'hotkey':
                if len(params) >= 1:
                    step['keys'] = [k.lower() for k in params[0].split(' + ')]
            elif step['type'] == 'text':
                if len(params) >= 1:
                    step['text'] = params[0]
                    step['insert_mode'] = False
            elif step['type'] == 'loop':
                if len(params) >= 2:
                    step['loop_type'] = params[0]
                    step['count'] = int(params[1]) if params[1] else 1
            elif step['type'] == 'clipboard':
                if len(params) >= 2:
                    step['column'] = params[0]
                    step['row'] = params[1].replace('行', '')
            
            return True
        except Exception as e:
            print(f"解析步骤文本时出错: {str(e)}")
            return False

    def clear_code(self):
        """清空所有代码"""
        # 清空steps列表
        self.steps.clear()
        # 更新代码文本
        self.update_code_text()
    
    # ================================================================
    # AI 脚本助手：复制 Prompt + 导入 AI 生成的脚本
    # ================================================================
    
    def copy_ai_prompt(self):
        """把完整的 AI 脚本生成 Prompt 复制到剪贴板"""
        QApplication.clipboard().setText(AI_SCRIPT_PROMPT)
        self._flash_status("✅ AI Prompt 已复制到剪贴板，粘贴给 AI 即可", "success", duration=3000)
    
    def import_ai_script(self):
        """弹出对话框，粘贴 AI 返回的 JSON 脚本，自动提取校验并导入"""
        # 构造粘贴对话框
        dialog = QDialog(self)
        dialog.setWindowTitle("导入 AI 生成的脚本")
        dialog.resize(600, 450)
        dialog.setWindowFlags(dialog.windowFlags() | Qt.WindowStaysOnTopHint)
        
        layout = QVBoxLayout(dialog)
        
        # 说明
        tip = QLabel("把 AI 返回的 JSON 粘贴到下方，点击「导入并校验」自动处理")
        tip.setStyleSheet("color: #666;")
        tip.setWordWrap(True)
        layout.addWidget(tip)
        
        # 粘贴框
        paste_edit = QPlainTextEdit()
        paste_edit.setPlaceholderText("在此粘贴 AI 返回的内容...\n（AI 可能在 JSON 外面包了 ```json``` 或解释文字，程序会自动提取）")
        layout.addWidget(paste_edit, 1)
        
        # 按钮行
        btn_row = QHBoxLayout()
        btn_row.addStretch()
        
        validate_btn = QPushButton("导入并校验")
        validate_btn.setDefault(True)
        
        cancel_btn = QPushButton("取消")
        cancel_btn.clicked.connect(dialog.reject)
        
        btn_row.addWidget(cancel_btn)
        btn_row.addWidget(validate_btn)
        layout.addLayout(btn_row)
        
        # 结果显示标签（初始隐藏）
        result_label = QLabel("")
        result_label.setWordWrap(True)
        result_label.setStyleSheet("padding: 6px; border-radius: 4px;")
        layout.addWidget(result_label)
        
        import_ok = [False]  # 用列表包装以便在闭包里修改
        
        def do_import():
            raw = paste_edit.toPlainText().strip()
            if not raw:
                result_label.setText("⚠️ 粘贴框是空的")
                result_label.setStyleSheet("padding: 6px; border-radius: 4px; color: #e67e22; background: #fef9e7;")
                return
            
            # 1. 提取 JSON
            json_text = self._extract_json(raw)
            if json_text is None:
                result_label.setText("❌ 未能从 AI 返回内容中提取到 JSON，请检查格式")
                result_label.setStyleSheet("padding: 6px; border-radius: 4px; color: #c0392b; background: #fdedec;")
                return
            
            # 2. 解析 JSON
            try:
                data = json.loads(json_text)
            except json.JSONDecodeError as e:
                result_label.setText(f"❌ JSON 语法错误：{e}")
                result_label.setStyleSheet("padding: 6px; border-radius: 4px; color: #c0392b; background: #fdedec;")
                return
            
            # 3. 拿到 steps
            if isinstance(data, dict):
                steps = data.get("steps", [])
            elif isinstance(data, list):
                steps = data  # AI 可能直接返回数组
            else:
                steps = []
            
            if not steps or not isinstance(steps, list):
                result_label.setText("❌ 未找到有效的 steps 数组")
                result_label.setStyleSheet("padding: 6px; border-radius: 4px; color: #c0392b; background: #fdedec;")
                return
            
            # 4. 校验 steps
            issues = self._validate_ai_steps(steps)
            
            if issues:
                # 有问题，显示但允许继续
                preview = "\n".join(f"  • {iss}" for iss in issues[:10])
                extra = f"\n（还有 {len(issues) - 10} 个问题未显示）" if len(issues) > 10 else ""
                
                reply = QMessageBox.question(
                    self, "发现问题",
                    f"导入脚本共 {len(steps)} 步，发现 {len(issues)} 个问题：\n\n"
                    f"{preview}{extra}\n\n"
                    f"是否仍然导入？（跳过有问题的步骤）",
                    QMessageBox.Yes | QMessageBox.No,
                    QMessageBox.No
                )
                if reply != QMessageBox.Yes:
                    dialog.reject()
                    return
            
            # 5. 过滤掉有严重问题的步骤（type 不支持的）
            valid_types = {'mouse_move', 'mouse_click', 'mouse_drag', 'key_press',
                          'hotkey', 'text', 'wait', 'scroll', 'clipboard',
                          'screenshot', 'loop'}
            clean_steps = [s for s in steps if isinstance(s, dict) and s.get('type') in valid_types]
            
            if len(clean_steps) < len(steps):
                logger.warning(f"AI 导入：过滤掉 {len(steps) - len(clean_steps)} 个无效步骤")
            
            # 6. 导入到程序
            self.steps.clear()
            self.steps.extend(clean_steps)
            self.update_code_text()
            
            import_ok[0] = True
            dialog.accept()
        
        validate_btn.clicked.connect(do_import)
        
        dialog.exec_()
        
        if import_ok[0]:
            self._flash_status(f"✅ 已导入 {len(self.steps)} 步 AI 脚本", "success", duration=3000)
    
    @staticmethod
    def _extract_json(raw_text: str) -> Optional[str]:
        """从 AI 返回文本中提取 JSON 对象，处理 ```json``` 包裹和前后解释文字"""
        text = raw_text.strip()
        
        # 方法 1：匹配 ```json ... ``` 或 ``` ... ``` 代码块
        code_block = re.search(
            r'```(?:json)?\s*(\{[\s\S]*?\}|\[[\s\S]*?\])\s*```',
            text, re.IGNORECASE
        )
        if code_block:
            return code_block.group(1)
        
        # 方法 2：直接尝试从第一个 { 到最后一个 }（或 [ 到 ]）
        # 先检查是否以 { 开头
        first_brace = text.find('{')
        last_brace = text.rfind('}')
        first_bracket = text.find('[')
        last_bracket = text.rfind(']')
        
        # 选择范围更大的那个
        if first_brace != -1 and last_brace != -1 and last_brace > first_brace:
            json_obj = text[first_brace:last_brace + 1]
            # 验证它能被解析
            try:
                json.loads(json_obj)
                return json_obj
            except json.JSONDecodeError:
                pass
        
        if first_bracket != -1 and last_bracket != -1 and last_bracket > first_bracket:
            json_arr = text[first_bracket:last_bracket + 1]
            try:
                json.loads(json_arr)
                return json_arr
            except json.JSONDecodeError:
                pass
        
        # 方法 3：原样返回，让调用方决定
        return None
    
    @staticmethod
    def _validate_ai_steps(steps: list) -> List[str]:
        """校验 AI 生成的 steps 数组，返回问题列表（空列表 = 无问题）"""
        issues = []
        
        SUPPORTED_TYPES = {
            'mouse_move', 'mouse_click', 'mouse_drag', 'key_press',
            'hotkey', 'text', 'wait', 'scroll', 'clipboard',
            'screenshot', 'loop'
        }
        
        REQUIRED_FIELDS = {
            'mouse_move': ['x', 'y'],
            'mouse_click': ['button', 'click_type'],
            'mouse_drag': ['button', 'start_x', 'start_y', 'end_x', 'end_y'],
            'key_press': ['key', 'key_type'],
            'hotkey': ['keys'],
            'text': ['text'],
            'wait': ['time'],
            'scroll': ['direction', 'amount'],
            'loop': ['loop_type'],
        }
        
        loop_stack = []
        
        for i, step in enumerate(steps):
            if not isinstance(step, dict):
                issues.append(f"第 {i+1} 步：不是有效的对象（是 {type(step).__name__}）")
                continue
            
            stype = step.get('type')
            
            if stype not in SUPPORTED_TYPES:
                issues.append(f"第 {i+1} 步：未知类型 '{stype}'")
                continue
            
            # 必填字段检查
            for field in REQUIRED_FIELDS.get(stype, []):
                if field not in step:
                    issues.append(f"第 {i+1} 步 ({stype})：缺少字段 '{field}'")
            
            # 坐标合理性（基本范围检查）
            if stype in ('mouse_move', 'mouse_click', 'mouse_drag'):
                coords = []
                if 'x' in step:
                    coords.append(step['x'])
                if 'y' in step:
                    coords.append(step['y'])
                if 'start_x' in step:
                    coords.append(step['start_x'])
                if 'start_y' in step:
                    coords.append(step['start_y'])
                if 'end_x' in step:
                    coords.append(step['end_x'])
                if 'end_y' in step:
                    coords.append(step['end_y'])
                
                for c in coords:
                    if isinstance(c, (int, float)) and not (-1000 <= c <= 5000):
                        issues.append(f"第 {i+1} 步：坐标值 {c} 看起来超出合理范围")
                        break
            
            # loop 配对检查
            if stype == 'loop':
                lt = step.get('loop_type', '')
                if lt == '开始':
                    loop_stack.append(i)
                elif lt == '结束':
                    if not loop_stack:
                        issues.append(f"第 {i+1} 步：有循环结束但前面没有开始，配对错误")
                    else:
                        loop_stack.pop()
        
        if loop_stack:
            issues.append(f"脚本末尾：还有 {len(loop_stack)} 个循环未关闭（缺少 loop_type:'结束'）")
        
        return issues

    def keyPressEvent(self, event: QEvent) -> None:
        """键盘事件处理"""
        # 现在使用全局热键监听器来处理获取鼠标位置的快捷键
        # 保留此方法以备将来使用
        pass

    # ================================================================
    # 定时启动调度（方案 A：进程内 QTimer）
    # ================================================================

    def _set_schedule_controls_enabled(self, enabled: bool) -> None:
        """定时启动复选框未勾选时，隐藏详细设置；勾选后展开"""
        self.schedule_detail_frame.setVisible(enabled)
        # 详细控件启用/禁用（运行中仍需要 disabled 保护）
        self.schedule_once_radio.setEnabled(enabled)
        self.schedule_daily_radio.setEnabled(enabled)
        self.schedule_weekly_radio.setEnabled(enabled)
        self.schedule_time_edit.setEnabled(enabled)
        self.schedule_date_edit.setEnabled(enabled and self.schedule_once_radio.isChecked())
        self.schedule_weekday_combo.setEnabled(enabled and self.schedule_weekly_radio.isChecked())
        self.schedule_toggle_btn.setEnabled(enabled)
        if hasattr(self, '_schedule_timer'):
            self.schedule_toggle_btn.setText("取消定时" if self._schedule_timer.isActive() else "启动定时")

    def _on_schedule_toggled(self, checked: bool) -> None:
        self._set_schedule_controls_enabled(checked)

    def _on_schedule_mode_changed(self, btn) -> None:
        """切换模式时更新日期/周几控件的启用状态"""
        mode = self.schedule_mode_group.id(btn)
        self.schedule_date_edit.setEnabled(mode == 0)  # 一次性
        self.schedule_weekday_combo.setEnabled(mode == 2)  # 每周

    def _on_schedule_toggle(self) -> None:
        """单个 toggle 按钮 — 根据当前状态启动或取消定时"""
        if self._schedule_timer.isActive():
            self._on_schedule_cancel()
        else:
            self._on_schedule_start()

    def _calc_next_run(self) -> 'datetime':
        """
        根据当前 UI 设置，计算下次触发时间（datetime）。
        一次性：指定日期 + 时间（已过则报错）
        每天：今天或明天的指定时间
        每周：下一个指定周几的指定时间
        """
        from datetime import datetime, timedelta
        mode = self.schedule_mode_group.checkedId()
        t = self.schedule_time_edit.time()
        h, m, s = t.hour(), t.minute(), t.second()

        if mode == 0:  # 一次性
            d = self.schedule_date_edit.date().toPython()
            target = datetime(d.year, d.month, d.day, h, m, s)
            if target <= datetime.now():
                raise ValueError("指定的日期和时间已经过了")
            return target

        elif mode == 1:  # 每天
            now = datetime.now()
            target = now.replace(hour=h, minute=m, second=s, microsecond=0)
            if target <= now:
                target += timedelta(days=1)
            return target

        else:  # 每周
            now = datetime.now()
            target = now.replace(hour=h, minute=m, second=s, microsecond=0)
            target_weekday = self.schedule_weekday_combo.currentIndex()  # 0=周一 ... 6=周日
            # Python weekday: 0=周一 ... 6=周日 ✓
            current_weekday = now.weekday()
            delta_days = target_weekday - current_weekday
            if delta_days <= 0 or target <= now:
                delta_days += 7
            target += timedelta(days=delta_days)
            return target

    def _on_schedule_start(self) -> None:
        """启动定时调度"""
        # 先检查脚本区有没有内容
        if not self.steps:
            QMessageBox.warning(
                self, "定时启动",
                "当前脚本区没有任何步骤，定时触发后将无事可做。\n"
                "请先录制或加载脚本，再启动定时。"
            )
            return
        try:
            next_run = self._calc_next_run()
        except ValueError as e:
            QMessageBox.warning(self, "定时启动", str(e))
            return

        self._schedule_next_run = next_run
        self._schedule_timer.start()
        self._update_schedule_status()
        self.schedule_toggle_btn.setText("取消定时")
        # 禁用参数修改（防止运行中改了和 next_run 不一致）
        self.schedule_enable_cb.setEnabled(False)
        self.schedule_once_radio.setEnabled(False)
        self.schedule_daily_radio.setEnabled(False)
        self.schedule_weekly_radio.setEnabled(False)
        self.schedule_time_edit.setEnabled(False)
        self.schedule_date_edit.setEnabled(False)
        self.schedule_weekday_combo.setEnabled(False)
        self.schedule_status_label.setStyleSheet("color: #2e7d32; font-weight: bold;")

    def _on_schedule_cancel(self) -> None:
        """取消定时调度"""
        self._schedule_timer.stop()
        self._schedule_next_run = None
        self._update_schedule_status()
        self.schedule_toggle_btn.setText("启动定时")
        # 恢复参数可修改
        self.schedule_enable_cb.setEnabled(True)
        if self.schedule_enable_cb.isChecked():
            self._set_schedule_controls_enabled(True)
        self.schedule_status_label.setStyleSheet("color: #888888;")

    def _update_schedule_status(self) -> None:
        """更新状态标签文字（含倒计时）"""
        if self._schedule_next_run is None:
            self.schedule_status_label.setText("状态：未启动")
            return
        from datetime import datetime
        remaining = self._schedule_next_run - datetime.now()
        total_sec = int(remaining.total_seconds())
        if total_sec < 0:
            self.schedule_status_label.setText("状态：触发中…")
            return
        hours, rem = divmod(total_sec, 3600)
        minutes, seconds = divmod(rem, 60)
        hms = f"{hours:02d}:{minutes:02d}:{seconds:02d}"
        self.schedule_status_label.setText(
            f"状态：等待中，距下次执行还有 {hms}"
        )

    def _schedule_tick(self) -> None:
        """QTimer 500ms 回调 — 检查是否到时间 + 更新倒计时"""
        from datetime import datetime
        self._update_schedule_status()
        if self._schedule_next_run is None:
            self._schedule_timer.stop()
            return
        if datetime.now() >= self._schedule_next_run:
            # 到点了！执行脚本
            logging.info(f"定时触发：{self._schedule_next_run} — 开始执行")
            self._play_beep()  # 声音提示
            # 取消定时（每天/每周会在执行完后自动重新计算）
            mode = self.schedule_mode_group.checkedId()
            if mode == 0:  # 一次性 — 触发完就停
                self._schedule_next_run = None
                self._schedule_timer.stop()
                # 恢复按钮状态
                self.schedule_toggle_btn.setText("启动定时")
                self.schedule_enable_cb.setEnabled(True)
                if self.schedule_enable_cb.isChecked():
                    self._set_schedule_controls_enabled(True)
            else:
                # 周期型 — 重新计算 next_run（基于刚触发的时间往后推）
                try:
                    # 把 now 设为触发点（避免同一秒重复触发）
                    next_run = self._recalc_next_run_from(datetime.now(), mode)
                    self._schedule_next_run = next_run
                    logging.info(f"定时重置：下次 {next_run}")
                except Exception as ex:
                    logging.error(f"定时重置失败: {ex}")
                    self._schedule_timer.stop()

            self._update_schedule_status()
            # 启动执行 —— QTimer tick 在主线程，直接调即可
            self._handle_schedule_fired()

    def _recalc_next_run_from(self, anchor: 'datetime', mode: int) -> 'datetime':
        """
        周期型定时触发后，基于 anchor 时刻重新计算下次触发时间。
        每天：anchor + 1天的指定时间（避免跨秒偏差）
        每周：anchor 之后的下一个指定周几
        """
        from datetime import datetime, timedelta
        t = self.schedule_time_edit.time()
        h, m, s = t.hour(), t.minute(), t.second()

        if mode == 1:  # 每天
            next_run = anchor.replace(hour=h, minute=m, second=s, microsecond=0)
            if next_run <= anchor:
                next_run += timedelta(days=1)
            return next_run

        else:  # 每周
            target_weekday = self.schedule_weekday_combo.currentIndex()
            current_weekday = anchor.weekday()
            next_run = anchor.replace(hour=h, minute=m, second=s, microsecond=0)
            delta_days = target_weekday - current_weekday
            if delta_days <= 0 or next_run <= anchor:
                delta_days += 7
            next_run += timedelta(days=delta_days)
            return next_run

    def _handle_schedule_fired(self) -> None:
        """定时触发事件处理（在主线程中调 start_execution）"""
        # 如果正在执行其他脚本，等当前执行完再触发 — 简单起见直接覆盖执行请求
        if hasattr(self, 'execution_thread') and self.execution_thread and self.execution_thread.is_alive():
            logging.warning("定时触发：当前已有脚本在执行，跳过本次")
            return
        self.start_execution()

    def _play_beep(self) -> None:
        """定时触发时的声音提示"""
        try:
            winsound.Beep(600, 150)
            winsound.Beep(1000, 150)
        except Exception:
            pass

    def toggle_always_on_top(self) -> None:
        """切换窗口置顶状态"""
        # 检查当前窗口是否置顶
        is_on_top = self.windowFlags() & Qt.WindowStaysOnTopHint
        
        if is_on_top:
            # 如果当前是置顶状态，取消置顶
            self.setWindowFlags(self.windowFlags() & ~Qt.WindowStaysOnTopHint)
            self.always_on_top_btn.setText("置顶")
        else:
            # 如果当前不是置顶状态，设置置顶
            self.setWindowFlags(self.windowFlags() | Qt.WindowStaysOnTopHint)
            self.always_on_top_btn.setText("取消置顶")
        
        # 使用showNormal()来最小化闪烁
        self.showNormal()
        self.raise_()
        self.activateWindow()
    
    def event(self, event: QEvent) -> bool:
        """事件处理方法，用于处理User事件"""
        if event.type() == QEvent.User:
            # 检查是否是执行进度更新事件
            if hasattr(event, 'progress_update') and event.progress_update:
                # 处理执行进度更新事件
                step_index = event.step_index
                step_name = event.step_name
                progress = event.progress
                
                # 更新当前步骤索引
                self.current_step_index = step_index
                
                # 组装循环显示（顺序：外层循环 → 内部循环 → 行进度 → 步骤名）
                # 统一格式：大数（总数）在左 / 小数（当前）在右
                total_steps = len(self.steps)
                prefix_parts = []

                # ① 外层执行模式循环（count/interval）—— 用户设定的"执行 N 次"
                outer_round = getattr(event, 'outer_round', 1)
                outer_total = getattr(event, 'outer_total', None)
                if outer_total is not None:
                    # count 模式：固定总次数 → 大数在左：5/2（共5轮/当前第2轮）
                    prefix_parts.append(f"{outer_total}/{outer_round}")
                elif outer_round > 1:
                    # interval 模式：无限循环，只显示当前轮次（无总数）
                    prefix_parts.append(f"∞/{outer_round}")

                # ② 脚本内部 loop 步骤 → 大数在左
                loop_info = getattr(event, 'loop_info', None)
                if loop_info:
                    cur, total = loop_info[-1]
                    prefix_parts.append(f"{total}/{cur}")

                # 组合：有循环前缀就包上 []，没有就留空
                loop_prefix = f"[{' · '.join(prefix_parts)}] " if prefix_parts else ""

                # ③ 行进度 → 大数（总步数）在左，小数（当前）在右
                # ④ 步骤名
                progress_text = f"执行进度：{loop_prefix}{total_steps}/{step_index + 1} ({progress}%) - [{step_name}]"
                self.execution_progress_label.setText(progress_text)
                
                # 更新代码文本框，高亮当前行
                self.update_code_text(highlight_index=step_index)
                return True
            # 检查是否是清除高亮事件
            elif hasattr(event, 'clear_highlight') and event.clear_highlight:
                # 清除高亮，恢复正常显示
                self.current_step_index = -1
                self.execution_progress_label.setText("执行进度：已完成 ✓")
                self.execution_progress_label.setStyleSheet('''
                    QLabel {
                        background-color: #d4edda;
                        border: 2px solid #28a745;
                        border-radius: 4px;
                        padding: 5px;
                        font-size: 9pt;
                        font-weight: bold;
                        color: #155724;
                    }
                ''')
                self.update_code_text(highlight_index=-1)
                return True
            # 检查是否是获取鼠标位置的事件
            elif hasattr(event, 'get_pos_event') and event.get_pos_event:
                # 处理获取鼠标位置事件
                self.get_mouse_position()
                return True
            # 检查是否是执行下一行的事件
            elif hasattr(event, 'next_line_event') and event.next_line_event:
                # 处理执行下一行事件
                self.execute_next_line()
                return True
            # 检查是否是热键事件
            elif hasattr(event, '__class__') and event.__class__.__name__ == 'HotkeyEvent':
                # 处理热键事件，调用start_execution
                self.start_execution()
                return True
            # 检查是否是Ctrl+Space事件
            elif hasattr(event, '__class__') and event.__class__.__name__ == 'CtrlSpaceEvent':
                # 处理Ctrl+Space事件，更新热键输入框
                # 找到当前有焦点的热键输入框并更新
                if self.hotkey_entry.hasFocus():
                    self.hotkey_entry.setText("Ctrl + Space")
                elif self.start_btn_entry.hasFocus():
                    self.start_btn_entry.setText("Ctrl + Space")
                return True
            # 检查是否是数据执行完成事件
            elif hasattr(event, 'data_complete') and event.data_complete:
                # 处理数据执行完成事件
                QMessageBox.information(self, "数据执行完成", "所有数据行已处理完毕，请重新加载数据以继续执行")
                return True
            # 检查是否是更新执行行显示事件
            elif hasattr(event, 'row_text'):
                # 处理更新执行行显示事件
                self.current_row_label.setText(event.row_text)
                return True
            # 检查是否是清空捕获内容事件
            elif hasattr(event, 'clear_capture') and event.clear_capture:
                # 处理清空捕获内容事件
                if hasattr(self, 'clear_capture_content'):
                    self.clear_capture_content()
                return True
            else:
                # 普通User事件，更新按钮状态
                self.start_btn.setText("开始执行")
                # 播放停止执行的提示音
                self.play_stop_sound()
                # 恢复进度标签初始状态
                self.execution_progress_label.setText("执行进度：未开始")
                self.execution_progress_label.setStyleSheet('''
                    QLabel {
                        background-color: #f8f9fa;
                        border: 2px solid #28a745;
                        border-radius: 4px;
                        padding: 5px;
                        font-size: 9pt;
                        font-weight: bold;
                        color: #28a745;
                    }
                ''')
                return True
        return super().event(event)
    
    def _check_excel_dependencies(self) -> bool:
        """检查Excel相关依赖是否安装"""
        # 由于已经在模块级别直接导入了openpyxl，这里只需要检查是否能正常使用
        try:
            # 尝试使用openpyxl的一个简单功能，验证它是否正常工作
            wb = Workbook()
        except Exception as e:
            QMessageBox.critical(self, "错误", f"openpyxl库加载失败：{str(e)}\n请确保已安装openpyxl库\n命令：pip install openpyxl")
            return False
        
        return True
    
    def _get_excel_file_path(self) -> Optional[str]:
        """获取Excel文件路径"""
        # 打开文件对话框，让用户选择Excel文件
        file_path, _ = QFileDialog.getOpenFileName(
            self, "选择Excel文件", "", "Excel文件 (*.xlsx *.xls)"
        )
        
        return file_path if file_path else None
    
    def _process_excel_data(self, file_path: str) -> bool:
        """处理Excel数据"""
        try:
            # 使用openpyxl读取Excel文件，优化加载选项
            wb = load_workbook(file_path, data_only=True, read_only=True)
            ws = wb.active  # 使用活动工作表
            
            self.data_file_path = file_path
            
            # 将数据转换为列表格式，便于消耗
            all_rows = []
            # 使用生成器表达式和列表推导式提高效率
            all_rows = [[str(cell) if cell is not None else "" for cell in row] 
                       for row in ws.iter_rows(values_only=True)]
            
            # 单独存储表头
            if all_rows:
                self.data_header = all_rows[0]
                # 只存储数据行到 data_list
                self.data_list = all_rows[1:]
            else:
                self.data_header = []
                self.data_list = []
            
            # 初始化数据计数器
            self.data_counter = 0
            
            # 保存总行数
            self.total_data_rows = len(self.data_list)
            
            # 更新当前执行行显示
            self.current_row_label.setText(f"执行行：{self.data_counter}/{self.total_data_rows}")
            
            # 自动切换到数据模式
            self.mode_combobox.setCurrentText("数据模式")
            
            # 更新剪切板下拉框选项，根据Excel数据的列数
            self.update_clipboard_options()
            
            # 获取行数和列数
            row_count = len(self.data_list)
            col_count = len(self.data_list[0]) if row_count > 0 else 0
            
            # 显示成功消息
            self.show_message("成功", f"Excel文件加载成功！\n文件：{os.path.basename(file_path)}\n行数：{row_count}\n列数：{col_count}\n已自动切换到数据模式\n已更新剪切板选项\n已初始化数据计数器")
            return True
        except Exception as e:
            # 记录错误日志
            logger.error(f"加载Excel文件失败：{str(e)}")
            self.show_message("错误", f"加载Excel文件失败：{str(e)}")
            return False
    
    def load_data(self) -> None:
        """加载Excel数据"""
        # 检查依赖
        if not self._check_excel_dependencies():
            return
        
        # 获取文件路径
        file_path = self._get_excel_file_path()
        if not file_path:
            return  # 用户取消选择
        
        # 处理数据
        self._process_excel_data(file_path)
    
    def update_clipboard_options(self) -> None:
        """根据Excel数据的列数和行数更新下拉框选项"""
        if not self.data_list and not hasattr(self, 'data_header'):
            return
        
        # 清空下拉框
        self.clipboard_combobox.clear()
        self.row_combobox.clear()
        
        # 获取列数（优先使用表头，如果没有则使用数据行）
        col_count = 0
        if hasattr(self, 'data_header') and self.data_header:
            col_count = len(self.data_header)
        elif self.data_list:
            col_count = len(self.data_list[0])
        
        # 根据列数添加选项
        if col_count > 0:
            for i in range(col_count):
                # 将数字转换为字母（A=0, B=1, ..., Z=25, AA=26, AB=27, ...）
                column_name = ""
                num = i
                while num >= 0:
                    column_name = chr(65 + num % 26) + column_name
                    num = num // 26 - 1
                    if num < 0:
                        break
                self.clipboard_combobox.addItem(column_name)
        
        # 根据Excel数据的行数添加行号选项
        row_count = len(self.data_list)
        for i in range(row_count):
            self.row_combobox.addItem(str(i + 1))  # 行号从1开始
    
    def select_table_column(self, table_widget, column):
        """选择表格列"""
        # 取消所有选择
        table_widget.clearSelection()
        
        # 选择整列
        for row in range(table_widget.rowCount()):
            item = table_widget.item(row, column)
            if item:
                item.setSelected(True)
        
        # 滚动到选中的列
        table_widget.scrollToItem(table_widget.item(0, column) if table_widget.rowCount() > 0 else None, table_widget.PositionAtCenter)
    
    def start_monitoring(self):
        """开始监控剪贴板"""
        if not self.is_monitoring:
            # 开始监控前清空捕获内容和剪贴板，防止数据串扰
            if hasattr(self, 'clear_capture_content'):
                self.clear_capture_content()
            
            self.is_monitoring = True
            self.capture_content = []
            self.capture_content_list.clear()
            self.last_clipboard_content = ""
            
            # 重置占位符按钮为默认2个
            self.update_placeholder_buttons(2)
            
            # 启动监控线程
            import threading
            self.monitor_thread = threading.Thread(target=self._monitor_clipboard)
            self.monitor_thread.daemon = True
            self.monitor_thread.start()
            
            # 更新UI状态
            self.start_monitor_btn.setText("监控中...")
            self.start_monitor_btn.setEnabled(False)
            
            # 更新执行方式页面的开始监控按钮状态
            if hasattr(self, 'start_monitor_exec_btn'):
                self.start_monitor_exec_btn.setText("监控中...")
                self.start_monitor_exec_btn.setEnabled(False)
                
            self.stop_monitor_btn.setEnabled(True)
            self.reset_btn.setEnabled(True)
    
    def stop_monitoring(self):
        """停止监控剪贴板"""
        self.is_monitoring = False
        if self.monitor_thread:
            self.monitor_thread.join(timeout=1.0)
        
        # 更新UI状态
        self.start_monitor_btn.setText("开始监控")
        self.start_monitor_btn.setEnabled(True)
        
        # 更新执行方式页面的开始监控按钮状态
        if hasattr(self, 'start_monitor_exec_btn'):
            self.start_monitor_exec_btn.setText("开始监控")
            self.start_monitor_exec_btn.setEnabled(True)
            
        self.stop_monitor_btn.setEnabled(False)
        
        # 更新预览
        self.update_preview()
    
    def reset_monitoring(self):
        """重置监控状态"""
        self.is_monitoring = False
        if self.monitor_thread:
            self.monitor_thread.join(timeout=1.0)
        
        self.capture_content = []
        self.capture_content_list.clear()
        self.last_clipboard_content = ""
        
        # 重置占位符按钮为默认2个
        self.update_placeholder_buttons(2)
        
        # 更新UI状态
        self.start_monitor_btn.setText("开始监控")
        self.start_monitor_btn.setEnabled(True)
        
        # 更新执行方式页面的开始监控按钮状态
        if hasattr(self, 'start_monitor_exec_btn'):
            self.start_monitor_exec_btn.setText("开始监控")
            self.start_monitor_exec_btn.setEnabled(True)
            
        self.stop_monitor_btn.setEnabled(False)
        self.reset_btn.setEnabled(False)
        
        # 更新预览
        self.update_preview()
    
    def clear_capture_content(self):
        """清空捕获内容"""
        self.capture_content = []
        self.capture_content_list.clear()
        self.last_clipboard_content = ""
        
        # 清空剪贴板
        import pyperclip
        pyperclip.copy("")
        
        # 重置占位符按钮为默认2个
        self.update_placeholder_buttons(2)
        
        # 更新预览
        self.update_preview()
    
    def _monitor_clipboard(self):
        """监控剪贴板变化的线程函数"""
        import pyperclip
        import time
        
        while self.is_monitoring:
            try:
                current_content = pyperclip.paste()
                if current_content and current_content != self.last_clipboard_content:
                    self.last_clipboard_content = current_content
                    self.capture_content.append(current_content)
                    
                    # 发送信号到主线程更新UI
                    self.clipboard_updated.emit(current_content)
                
                # 短暂休眠，减少CPU占用
                time.sleep(0.1)
            except Exception as e:
                # 记录错误日志
                logger.error(f"监控剪贴板时出错: {str(e)}")
                # 延长错误时的休眠时间，减少重试频率
                time.sleep(0.5)
                pass
    
    def customEvent(self, event):
        """处理自定义事件"""
        # —— 新增：Recorder 的自定义事件（QEvent.User + 200）——
        if getattr(event, 'type', lambda: None)() == QEvent.User + 200:
            etype = event.etype
            kw = event.kwargs
            if etype == 'step_added':
                self._schedule_rec_ui_update()
            elif etype == 'state_changed':
                self._update_recorder_ui_state(kw['state'])
            elif etype == 'recorder_error':
                QMessageBox.critical(
                    self, "录制错误",
                    kw.get('msg', '录制器启动失败，请以管理员身份运行或关闭杀毒软件后重试')
                )
            elif etype == 'recorder_action':
                # 控制热键触发的动作（从 Recorder 的 pynput 子线程转发来）
                action = kw.get('action')
                # 先把窗口从最小化恢复，让用户能看到状态变化
                if self.isMinimized():
                    self.showNormal()
                    self.raise_()
                if action == 'start' and self.recorder.get_state() == Recorder.STATE_IDLE:
                    self._on_rec_start()
                elif action == 'stop' and self.recorder.get_state() != Recorder.STATE_IDLE:
                    self._on_rec_stop()
                elif action == 'toggle_pause' and self.recorder.get_state() in (Recorder.STATE_RECORDING, Recorder.STATE_PAUSED):
                    self._on_rec_pause()
            return

        # —— 定时启动触发事件（QEvent.User + 110）——
        if getattr(event, 'type', lambda: None)() == QEvent.User + 110:
            self._handle_schedule_fired()
            return

        # 注：所有 QEvent.User 事件已在 event() 方法中通过 hasattr 分发处理完毕，
        # customEvent 不会再收到 QEvent.User 类型事件，此处不再重复处理。

        # 调用父类的customEvent方法
        super().customEvent(event)

        # 处理清空捕获内容事件
        if hasattr(event, 'clear_capture') and event.clear_capture:
            if hasattr(self, 'clear_capture_content'):
                self.clear_capture_content()

        # 处理数据完成事件
        if hasattr(event, 'data_complete') and event.data_complete:
            QMessageBox.information(self, "提示", "数据已消耗完毕")
            # 停止执行
            if hasattr(self, 'running') and self.running:
                self.running = False
            # 更新按钮状态
            if hasattr(self, 'start_btn'):
                self.start_btn.setText("开始执行")

        # 处理更新执行行事件
        if hasattr(event, 'row_text'):
            if hasattr(self, 'current_row_label'):
                self.current_row_label.setText(event.row_text)
    
    def on_clipboard_updated(self, content):
        """处理剪贴板更新信号"""
        # 更新捕获内容列表
        self.capture_content_list.addItem(f"{len(self.capture_content)}. {content}")
        # 动态更新占位符按钮
        self.update_placeholder_buttons(len(self.capture_content))
        # 强制处理所有待处理的事件，确保UI更新立即生效
        QCoreApplication.processEvents()
        # 更新预览
        self.update_preview()
    
    def update_placeholder_buttons(self, count):
        """动态更新占位符按钮"""
        # 清除旧的占位符按钮
        for btn in self.placeholder_btns:
            btn.deleteLater()
        self.placeholder_btns.clear()
        
        # 找到占位符标签和分隔符标签的位置
        label_index = self.placeholder_container_layout.indexOf(self.placeholder_label)
        separator_index = self.placeholder_container_layout.indexOf(self.separator_label)
        
        # 在占位符标签后面插入新的占位符按钮
        for i in range(1, count + 1):
            btn = QPushButton(f"{{{i}}}")
            btn.setMaximumWidth(40)
            btn.clicked.connect(lambda checked=False, idx=i: self.insert_placeholder(idx))
            self.placeholder_btns.append(btn)
            # 插入到占位符标签后面，分隔符标签前面
            self.placeholder_container_layout.insertWidget(label_index + i, btn)
    
    def on_preset_template_changed(self, text):
        """当预设模板改变时的处理"""
        self.template_input.setText(text)
    
    def save_template(self):
        """保存模板到预设模板列表"""
        template = self.template_input.text().strip()
        if not template:
            QMessageBox.warning(self, "警告", "请先输入模板内容")
            return
        
        # 检查模板是否已存在
        current_items = [self.preset_template_combobox.itemText(i) for i in range(self.preset_template_combobox.count())]
        if template not in current_items:
            self.preset_template_combobox.addItem(template)
            QMessageBox.information(self, "成功", "模板已保存到预设模板列表")
        else:
            QMessageBox.information(self, "提示", "该模板已存在于预设模板列表中")
    
    def insert_placeholder(self, index):
        """在模板中插入占位符"""
        placeholder = f"{{{index}}}"
        current_text = self.template_input.text()
        cursor_pos = self.template_input.cursorPosition()
        new_text = current_text[:cursor_pos] + placeholder + current_text[cursor_pos:]
        self.template_input.setText(new_text)
        # 设置光标位置到插入的占位符后面
        self.template_input.setCursorPosition(cursor_pos + len(placeholder))
    
    def update_preview(self):
        """更新预览效果"""
        template = self.template_input.text()
        if not template:
            self.preview_text.setText("预览效果将显示在这里")
            return
        
        # 生成预览结果
        result = template
        for i, content in enumerate(self.capture_content, 1):
            placeholder = f"{{{i}}}"
            result = result.replace(placeholder, content)
        
        # 处理未填充的占位符
        import re
        result = re.sub(r'\{\d+\}', '', result)
        
        # 更新预览文本
        if result:
            self.preview_text.setText(result)
        else:
            self.preview_text.setText("预览效果将显示在这里")
    
    def auto_save_scheme(self):
        """自动保存方案"""
        scheme_name = self.scheme_combobox.currentText()
        if not scheme_name:
            return
        
        # 检查方案是否被锁定
        if scheme_name in self.locked_schemes:
            return
        
        scheme_data: Dict[str, Any] = {
            'steps': self.steps,
            'hotkey': self.start_btn_entry.text(),
            'get_pos_hotkey': self.get_pos_hotkey_entry.text(),
            'exec_mode': self.exec_mode_var,
            'interval': self.interval_entry.text(),
            'count': self.count_entry.text(),
            'step_settings': {
                'enabled': self.step_enable_check.isChecked() if hasattr(self, 'step_enable_check') else False,
                'direction': self.step_direction_combobox.currentText() if hasattr(self, 'step_direction_combobox') else 'y坐标',
                'value': self.step_value_entry.text() if hasattr(self, 'step_value_entry') else '40'
            },
            'template_settings': {
                'current_template': self.template_input.text(),
                'preset_templates': [self.preset_template_combobox.itemText(i) for i in range(self.preset_template_combobox.count())],
                'selected_preset_index': self.preset_template_combobox.currentIndex()
            }
        }
        
        try:
            # 确保方案目录存在
            if not os.path.exists(self.schemes_dir):
                os.makedirs(self.schemes_dir)
            
            scheme_path = os.path.join(self.schemes_dir, f"{scheme_name}.json")
            with open(scheme_path, 'w', encoding='utf-8') as f:
                json.dump(scheme_data, f, ensure_ascii=False, indent=2)
        except Exception as e:
            pass
    
    def save_template_settings(self):
        """只保存模板设置部分到当前方案"""
        scheme_name = self.scheme_combobox.currentText()
        if not scheme_name:
            return
        
        # 检查方案是否被锁定
        if scheme_name in self.locked_schemes:
            return
        
        scheme_path = os.path.join(self.schemes_dir, f"{scheme_name}.json")
        if not os.path.exists(scheme_path):
            return
        
        try:
            # 读取现有方案数据
            with open(scheme_path, 'r', encoding='utf-8') as f:
                scheme_data = json.load(f)
            
            # 只更新模板设置部分
            scheme_data['template_settings'] = {
                'current_template': self.template_input.text(),
                'preset_templates': [self.preset_template_combobox.itemText(i) for i in range(self.preset_template_combobox.count())],
                'selected_preset_index': self.preset_template_combobox.currentIndex()
            }
            
            # 写回方案文件
            with open(scheme_path, 'w', encoding='utf-8') as f:
                json.dump(scheme_data, f, ensure_ascii=False, indent=2)
        except Exception as e:
            pass
    
    def concat_and_set_clipboard(self):
        """拼接内容并设置到剪贴板"""
        template = self.template_input.text()
        if not template:
            from PySide2.QtWidgets import QMessageBox
            QMessageBox.warning(self, "警告", "请先设置拼接模板")
            return
        
        if not self.capture_content:
            from PySide2.QtWidgets import QMessageBox
            QMessageBox.warning(self, "警告", "请先捕获内容")
            return
        
        # 生成拼接结果
        result = template
        for i, content in enumerate(self.capture_content, 1):
            placeholder = f"{{{i}}}"
            result = result.replace(placeholder, content)
        
        # 处理未填充的占位符
        import re
        result = re.sub(r'\{\d+\}', '', result)
        
        # 设置到剪贴板
        try:
            import pyperclip
            pyperclip.copy(result)
            
            # 显示成功提示
            from PySide2.QtWidgets import QMessageBox
            QMessageBox.information(self, "成功", f"拼接结果已设置到剪贴板:\n{result}")
        except Exception as e:
            from PySide2.QtWidgets import QMessageBox
            QMessageBox.warning(self, "错误", f"设置剪贴板时出错: {str(e)}")
    
    def show_data(self) -> None:
        """展示加载的数据"""
        # 检查是否有数据加载
        if not self.data_list:
            QMessageBox.warning(self, "警告", "请先加载数据")
            return
        
        # 创建一个新的对话框
        dialog = QDialog(self)
        dialog.setWindowTitle(f"数据展示 - {os.path.basename(self.data_file_path)}")
        dialog.setMinimumSize(1000, 600)  # 调小对话框宽度
        
        # 创建垂直布局
        layout = QVBoxLayout(dialog)
        
        # 计算行数和列数
        total_rows = len(self.data_list)
        col_count = 0
        header_row = []
        
        # 优先使用单独存储的表头
        if hasattr(self, 'data_header') and self.data_header:
            header_row = self.data_header
            col_count = len(header_row)
        elif total_rows > 0:
            # 如果没有单独的表头，使用第一行数据作为表头
            header_row = self.data_list[0]
            col_count = len(header_row)
            # 移除表头行，只保留数据行
            self.data_list = self.data_list[1:]
            total_rows = len(self.data_list)
        
        # 检查是否有数据行
        if total_rows > 0:
            # 使用单独存储的表头或第一行数据作为标题
            data_rows = self.data_list
            data_row_count = total_rows
            
            # 创建字母标题（A, B, C...）
            letter_headers = []
            for i in range(col_count):
                # 将数字转换为字母（A=0, B=1, ..., Z=25, AA=26, AB=27, ...）
                column_name = ""
                temp_num = i
                while temp_num >= 0:
                    column_name = chr(65 + temp_num % 26) + column_name
                    temp_num = temp_num // 26 - 1
                    if temp_num < 0:
                        break
                letter_headers.append(column_name)
            
            # 创建数据表格
            table_widget = QTableWidget()
            table_widget.setRowCount(data_row_count)
            table_widget.setColumnCount(col_count)
            
            # 设置表格的水平表头（文件标题）
            table_widget.setHorizontalHeaderLabels(header_row)
            
            # 调整侧边行号栏宽度
            vertical_header = table_widget.verticalHeader()
            vertical_header.setMinimumWidth(30)  # 增加行号栏宽度
            vertical_header.setStyleSheet("QHeaderView::section { padding: 8px; font-weight: bold; text-align: center; }")
            
            # 调整水平表头样式
            horizontal_header = table_widget.horizontalHeader()
            horizontal_header.setStyleSheet("QHeaderView::section { padding: 8px; font-weight: bold; text-align: center; border: 1px solid #ddd; background-color: #e8e8e8; }")
            horizontal_header.setDefaultAlignment(Qt.AlignCenter)
            
            # 计算文件标题的宽度，作为最小宽度的参考
            font = table_widget.font()
            font_metrics = QFontMetrics(font)
            
            # 计算每列的最佳宽度（调小宽度）
            for col in range(col_count):
                # 计算文件标题的宽度
                title_width = font_metrics.horizontalAdvance(header_row[col]) + 30  # 30是左右内边距，比之前小
                # 计算字母标题的宽度
                letter_width = font_metrics.horizontalAdvance(letter_headers[col]) + 30
                # 计算数据列的最大宽度
                data_width = 70  # 默认最小宽度，比之前小
                for row in range(data_row_count):
                    if col < len(data_rows[row]):
                        value = data_rows[row][col]
                        text_width = font_metrics.horizontalAdvance(str(value)) + 20
                        if text_width > data_width:
                            data_width = text_width
                # 取最大值作为列宽，上限设为150
                column_width = min(max(title_width, letter_width, data_width, 70), 150)
                table_widget.setColumnWidth(col, column_width)
            
            # 填充数据表格
            for row in range(data_row_count):
                # 设置行号
                row_item = QTableWidgetItem(str(row + 1))
                row_item.setTextAlignment(Qt.AlignCenter)  # 行号居中显示
                table_widget.setVerticalHeaderItem(row, row_item)
                
                # 设置行高
                table_widget.setRowHeight(row, 30)  # 行高适当减小
                
                # 填充数据
                for col in range(col_count):
                    value = data_rows[row][col]
                    item = QTableWidgetItem(str(value) if value is not None else "")
                    item.setTextAlignment(Qt.AlignLeft | Qt.AlignVCenter)  # 数据左对齐
                    table_widget.setItem(row, col, item)
            
            # 创建字母标题行
            letter_header_widget = QWidget()
            letter_header_layout = QHBoxLayout(letter_header_widget)
            letter_header_layout.setContentsMargins(0, 0, 0, 0)
            letter_header_layout.setSpacing(0)
            
            # 添加行号占位符
            row_num_placeholder = QLabel()
            row_num_placeholder.setFixedWidth(vertical_header.width())
            row_num_placeholder.setStyleSheet("border: 1px solid #ddd; background-color: #f5f5f5; padding: 8px; font-weight: bold;")
            letter_header_layout.addWidget(row_num_placeholder)
            
            # 添加字母标题
            for i, letter in enumerate(letter_headers):
                letter_label = QLabel(letter)
                letter_label.setStyleSheet("padding: 8px; font-weight: bold; border: 1px solid #ddd; background-color: #f5f5f5;")
                letter_label.setAlignment(Qt.AlignCenter)  # 字母标题居中显示
                letter_label.setFixedWidth(table_widget.columnWidth(i))
                letter_label.setFixedHeight(30)  # 行高适当减小
                # 添加点击事件，点击字母标题时选择对应列
                letter_label.mousePressEvent = lambda event, col=i: self.select_table_column(table_widget, col)
                letter_header_layout.addWidget(letter_label)
            
            # 创建主容器
            main_widget = QWidget()
            main_layout = QVBoxLayout(main_widget)
            main_layout.setContentsMargins(0, 0, 0, 0)
            main_layout.setSpacing(0)
            
            # 创建字母标题行
            letter_header_widget = QWidget()
            letter_header_layout = QHBoxLayout(letter_header_widget)
            letter_header_layout.setContentsMargins(0, 0, 0, 0)
            letter_header_layout.setSpacing(0)
            
            # 添加行号占位符
            row_num_placeholder = QLabel()
            row_num_placeholder.setFixedWidth(vertical_header.width())
            row_num_placeholder.setStyleSheet("border: 1px solid #ddd; background-color: #f5f5f5; padding: 8px; font-weight: bold;")
            letter_header_layout.addWidget(row_num_placeholder)
            
            # 添加字母标题
            for i, letter in enumerate(letter_headers):
                letter_label = QLabel(letter)
                letter_label.setStyleSheet("padding: 8px; font-weight: bold; border: 1px solid #ddd; background-color: #f5f5f5;")
                letter_label.setAlignment(Qt.AlignCenter)  # 字母标题居中显示
                letter_label.setFixedWidth(table_widget.columnWidth(i))
                letter_label.setFixedHeight(30)  # 行高适当减小
                # 添加点击事件，点击字母标题时选择对应列
                letter_label.mousePressEvent = lambda event, col=i: self.select_table_column(table_widget, col)
                letter_header_layout.addWidget(letter_label)
            
            # 添加字母标题行和表格到主布局
            main_layout.addWidget(letter_header_widget)
            main_layout.addWidget(table_widget)
            
            # 添加到布局
            layout.addWidget(main_widget)
            
            # 连接字母标题行和表格的水平滚动条，确保同步滚动
            def sync_scrollbars():
                # 获取表格的水平滚动条位置
                scroll_pos = table_widget.horizontalScrollBar().value()
                # 设置字母标题行的水平滚动位置
                letter_header_widget.move(-scroll_pos, 0)
            
            # 连接表格的水平滚动条信号
            table_widget.horizontalScrollBar().valueChanged.connect(sync_scrollbars)
        else:
            # 没有数据行的情况
            table_widget = QTableWidget()
            table_widget.setRowCount(0)
            table_widget.setColumnCount(col_count)
            layout.addWidget(table_widget)
        
        # 显示对话框
        dialog.exec_()

if __name__ == "__main__":
    # Set Qt platform plugin path to fix "Could not find the Qt platform plugin 'windows'" error
    import os
    # 直接从当前 Python 环境已安装的 PySide2 模块定位 platforms 目录
    import PySide2
    _pyside2_install_dir = os.path.dirname(PySide2.__file__)
    _platforms_dir = os.path.join(_pyside2_install_dir, "plugins", "platforms")
    if os.path.exists(os.path.join(_platforms_dir, "qwindows.dll")):
        os.environ["QT_QPA_PLATFORM_PLUGIN_PATH"] = _platforms_dir
    
    # 创建应用程序实例
    app = QApplication(sys.argv)
    

    
    # 创建窗口实例
    window = MouseKeyboardAutomator()
    # 确保窗口在应用程序图标设置后再显示
    window.show()
    sys.exit(app.exec_())
    