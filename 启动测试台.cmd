@echo off
cd /d "%~dp0"
python -B -X utf8 -m preview.solo %*
if errorlevel 1 pause
