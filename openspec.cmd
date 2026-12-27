@echo off
setlocal
set "OPENSPEC_TELEMETRY=0"
call "%~dp0.tools\openspec\node_modules\.bin\openspec.cmd" %*
exit /b %errorlevel%
