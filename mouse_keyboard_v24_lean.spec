# -*- mode: python ; coding: utf-8 -*-
# 鼠标键盘自动化 V3.0 — PyInstaller spec（瘦身优化版）
# 优化：只保留必要的 PySide2 plugins/translations，砍掉 ~10MB 无用文件

import os
import PyInstaller.utils.hooks as hookutils

block_cipher = None

a = Analysis(
    ['mouse_keyboard.py'],
    pathex=['E:\\d_python\\练习包\\鼠标键盘自动化'],
    binaries=[],
    datas=[
        ('schemes', 'schemes'),
        ('icon.ico', '.'),
    ],
    hiddenimports=[
        'pyautogui',
        'pyperclip',
        'pynput.keyboard',
        'pynput.mouse',
        'PIL.Image',
        'openpyxl',
        'winsound',
        'pyexpat',
        'xml.parsers.expat',
    ],
    hookspath=[],
    runtime_hooks=[],
    excludes=[
        # 大型科学计算
        'numpy', 'scipy', 'matplotlib', 'pandas', 'tensorflow', 'torch',
        'sklearn', 'keras', 'xgboost', 'lightgbm', 'cv2',
        # Web
        'IPython', 'jupyter', 'notebook', 'qtconsole',
        'requests', 'urllib3', 'beautifulsoup4', 'selenium',
        # 数据库
        'sqlalchemy', 'pymongo', 'redis', 'psycopg2',
        # 其他 GUI 框架
        'pyqt5', 'wxPython', 'kivy',
        # tkinter 已经用 PySide2 替代截图方案，可以整体砍掉（省 tcl/tk 运行时 ~6MB）
        'tkinter', '_tkinter', 'tk', 'tcl',
        # 冗余 PySide2 模块
        'PySide2.Qt3DCore', 'PySide2.Qt3DExtras', 'PySide2.Qt3DInput',
        'PySide2.Qt3DLogic', 'PySide2.Qt3DRender', 'PySide2.Qt3DAnimation',
        'PySide2.Qt3DQuickAnimation', 'PySide2.Qt3DQuickExtras',
        'PySide2.Qt3DQuickInput', 'PySide2.Qt3DQuickRender',
        'PySide2.Qt3DQuickScene2D', 'PySide2.Qt3DQuick',
        'PySide2.QtCharts', 'PySide2.QtDataVisualization',
        'PySide2.QtGamepad', 'PySide2.QtHelp',
        'PySide2.QtLocation', 'PySide2.QtMultimedia',
        'PySide2.QtMultimediaWidgets', 'PySide2.QtMultimediaQuick',
        'PySide2.QtNetworkAuth', 'PySide2.QtPositioning',
        'PySide2.QtPurchasing', 'PySide2.QtQuick',
        'PySide2.QtQuick3D', 'PySide2.QtQuickControls2',
        'PySide2.QtQuickWidgets', 'PySide2.QtRemoteObjects',
        'PySide2.QtScxml', 'PySide2.QtSensors', 'PySide2.QtSerialBus',
        'PySide2.QtSerialPort', 'PySide2.QtTest', 'PySide2.QtWebChannel',
        'PySide2.QtWebEngine', 'PySide2.QtWebEngineCore',
        'PySide2.QtWebEngineWidgets', 'PySide2.QtWebSockets', 'PySide2.QtWebView',
        'PySide2.QtSql', 'PySide2.QtXml', 'PySide2.QtOpenGL',
        'PySide2.QtPrintSupport', 'PySide2.QtSvg', 'PySide2.QtDBus',
        'PySide2.QtNetwork', 'PySide2.QtPdf', 'PySide2.QtBluetooth',
        'PySide2.QtNfc', 'PySide2.QtAxContainer', 'PySide2.QtAxServer',
        'PySide2.QtDesigner', 'PySide2.QtScript', 'PySide2.QtScriptTools',
        'PySide2.QtUiTools', 'PySide2.QtXmlPatterns',
        'PySide2.QtQuickTemplates2',
        # 漏掉的大模块：打包日志里看到它们被收集但程序根本不用
        'PySide2.QtQml',
        'PySide2.QtQuick',
        'PySide2.QtQuick3D',
        'PySide2.QtVirtualKeyboard',
        'PySide2.Qt3DAnimation',
        'PySide2.Qt3DQuick',
        'PySide2.Qt3DQuickAnimation',
        'PySide2.Qt3DQuickExtras',
        'PySide2.Qt3DQuickInput',
        'PySide2.Qt3DQuickRender',
        'PySide2.Qt3DQuickScene2D',
        # PIL 子模块不能乱砍 —— PIL.Image 内部会 import ImageMode / ImageFilter 等，
        # 只要 PIL 根包在，PyInstaller 会自动按 import 链分析，手动 excludes 会崩
    ],
    win_no_prefer_redirects=False,
    win_private_assemblies=False,
    cipher=block_cipher,
    noarchive=False,
)

# ============================================================
# 关键：过滤 PySide2 binaries，只保留必要的 plugins 和 translations
# ============================================================

def _filter_pyside2_binaries(binary_list):
    """过滤 PySide2 收集的 binaries — 只过滤 plugins，根目录 DLL 让 PySide2 hook 管"""
    # === PLATFORMS ===
    keep_platforms = {'qwindows.dll', 'qdirect2d.dll'}

    # === IMAGEFORMATS ===
    keep_imageformats = {'qjpeg.dll', 'qpng.dll', 'qico.dll'}

    # === STYLES ===
    keep_styles = {'qwindowsvistastyle.dll'}

    keep_plugins_map = {
        'platforms': keep_platforms,
        'imageformats': keep_imageformats,
        'styles': keep_styles,
    }
    drop_plugin_dirs = {'platformthemes', 'platforminputcontexts', 'generic', 'iconengines'}

    result = []
    dropped_count = 0
    for dest, src, typecode in binary_list:
        parts = dest.replace('/', os.sep).split(os.sep)

        # === PLUGINS ===
        if len(parts) >= 3 and parts[0] == 'PySide2' and parts[1] == 'plugins':
            plugin_dir = parts[2]
            fname = parts[-1]
            if plugin_dir in drop_plugin_dirs:
                dropped_count += 1
                continue
            if plugin_dir in keep_plugins_map:
                if fname in keep_plugins_map[plugin_dir]:
                    result.append((dest, src, typecode))
                else:
                    dropped_count += 1
                continue
            result.append((dest, src, typecode))
            continue

        # 其他全部保留（包括 PySide2 根目录所有 Qt5 DLL）
        result.append((dest, src, typecode))

    if dropped_count:
        print(f"[优化] 过滤掉 {dropped_count} 个冗余 PySide2 plugin 文件")
    return result


# 应用过滤
a.binaries = _filter_pyside2_binaries(a.binaries)

# datas 里也要过滤 translations（.qm 文件通常在 datas 里）
def _filter_pyside2_datas(datas_list):
    """过滤 PySide2 translations datas"""
    result = []
    dropped = 0
    for dest, src, typecode in datas_list:
        parts = dest.replace('/', os.sep).split(os.sep)
        # translations: 只留 zh_CN 和 en
        if len(parts) >= 2 and parts[0] == 'PySide2' and parts[1] == 'translations':
            fname = parts[-1]
            if '_zh_CN' in fname or fname.endswith('_en.qm'):
                result.append((dest, src, typecode))
            else:
                dropped += 1
            continue
        result.append((dest, src, typecode))
    if dropped:
        print(f"[优化] datas 过滤掉 {dropped} 个冗余 translation 文件")
    return result

a.datas = _filter_pyside2_datas(a.datas)

pyz = PYZ(a.pure, a.zipped_data, cipher=block_cipher)

ex = EXE(
    pyz,
    a.scripts,
    a.binaries,
    a.zipfiles,
    a.datas,
    [],
    name='鼠标键盘自动化V3.0',
    debug=False,
    bootloader_ignore_signals=False,
    strip=False,
    upx=True,
    upx_exclude=[
        'python39.dll',
        'vcruntime140.dll', 'vcruntime140_1.dll',
        'msvcp140.dll', 'msvcp140_1.dll', 'msvcp140_2.dll',
        '_ctypes.pyd', '_ssl.pyd', '_socket.pyd', '_hashlib.pyd',
        '_bz2.pyd', '_lzma.pyd', 'pyexpat.pyd', 'select.pyd',
        'unicodedata.pyd', 'zlib.pyd',
        'PySide2\\Qt5Core.dll', 'PySide2\\Qt5Gui.dll', 'PySide2\\Qt5Widgets.dll',
        'PySide2\\pyside2.abi3.dll', 'shiboken2\\shiboken2.abi3.dll',
    ],
    runtime_tmpdir=None,
    console=False,
    disable_windowed_traceback=False,
    target_arch=None,
    codesign_identity=None,
    entitlements_file=None,
    icon='icon.ico',
    onefile=True,
)
