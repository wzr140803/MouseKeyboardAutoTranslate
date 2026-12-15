# 鼠标键盘自动化工具

基于 Python + PySide2 开发的 Windows 桌面自动化工具，支持录制回放、脚本编辑、定时执行等功能。

## ✨ 功能特性

- **全局录制** — 鼠标移动、点击、双击、拖动、键盘输入、组合键、侧键全捕获
- **回放执行** — 可调节速度倍率（0.5x ~ 10x），支持暂停/继续/停止
- **脚本编辑** — JSON 格式脚本，支持手动编辑、从中间步骤执行、循环嵌套
- **定时启动** — 支持一次性、每天、每周三种模式
- **方案管理** — 录制完成自动保存为方案，一键加载执行
- **AI 脚本生成** — 内置 Prompt 模板，可让 AI 直接生成/修改脚本

## 📦 环境要求

- Windows 10 / 11（需管理员权限录制全局键鼠）
- Python 3.8+
- PySide2、pyautogui、pynput、Pillow、openpyxl

## 🚀 使用

### 直接运行 exe
下载 `dist/鼠标键盘自动化V3.0.exe` 双击即可，首次运行建议管理员权限。

### 从源码运行
```bash
pip install PySide2 pyautogui pynput Pillow openpyxl
python mouse_keyboard.py
```

### 从源码打包
```bash
pip install pyinstaller
pyinstaller mouse_keyboard_v24_lean.spec
```

## 📂 文件说明

| 文件 | 说明 |
|---|---|
| `mouse_keyboard.py` | 主程序源码 |
| `mouse_keyboard_v24_lean.spec` | PyInstaller 打包配置 |
| `icon.ico` | 程序图标 |
| `dist/鼠标键盘自动化V3.0.exe` | 打包好的可执行文件 |
| `dist/schemes/` | 示例脚本方案 |
