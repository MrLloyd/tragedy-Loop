@echo off
cd /d "%~dp0"
python -B -m preview.room --choose
pause