@echo off
rem  Starts Offline Sudomemo. The first start downloads what is missing into the folder "program".
rem  Nothing is installed on this computer: delete this whole folder and everything is gone.
setlocal EnableExtensions DisableDelayedExpansion
title Offline Sudomemo
set "OFFLINE_SUDOMEMO_STARTER=1"
set "TOOLS=%SystemRoot%\System32"

pushd "%~dp0program" 2>nul || goto packed
if not exist "offline_sudomemo.py" goto packed

set "CPU=%PROCESSOR_ARCHITECTURE%"
if defined PROCESSOR_ARCHITEW6432 set "CPU=%PROCESSOR_ARCHITEW6432%"
set "KIND="
if /i "%CPU%"=="AMD64" set "KIND=amd64" & set "SHA256=52b9775fe08eb7344068fb2ea161482cd78fdccbbe921603271cd60aaaec5964"
if /i "%CPU%"=="ARM64" set "KIND=arm64" & set "SHA256=e3468b4af2bec7dd6390a271f347213b1a18658b0bf33a9d2b73554a2fba536e"
if /i "%CPU%"=="x86" set "KIND=win32" & set "SHA256=f1543601436a99754e06c366269424551fe78fd204a17d08b159ff6e64ac0128"
set "OWN=runtime\windows-%KIND%"
set "PYTHON=%OWN%\python.exe"
set "TRIED="
if exist "%OWN%\ready.txt" if exist "%PYTHON%" goto start

echo.
echo   Welcome to Offline Sudomemo!
echo.
echo   This is the first start on this computer, so the parts it needs are downloaded now
echo   (about 13 MB). That happens only once. Everything stays inside this folder, and
echo   nothing is installed on your computer.
echo.
md runtime 2>nul
2>nul (copy /y nul "runtime\test-%RANDOM%.tmp" >nul) || goto readonly
del /q "runtime\test-*.tmp" 2>nul

:setup
if exist "%OWN%\ready.txt" if exist "%PYTHON%" goto start
if defined TRIED goto installed
2>nul (9>>"runtime\setup.lock" ver >nul) || (
  echo   Another window is already doing this. Waiting for it...
  "%TOOLS%\ping.exe" -n 4 127.0.0.1 >nul
  goto setup
)
9>>"runtime\setup.lock" call :install
goto setup

:install
set "TRIED=1"
if not defined KIND exit /b 1
set "FILE=runtime\python-%KIND%.zip"
call :good && goto unpack
if not exist "%TOOLS%\curl.exe" exit /b 1
echo   Downloading Python, the language this program is written in, from python.org:
for %%O in ("" "--ssl-no-revoke") do (
  "%TOOLS%\curl.exe" %%~O -f -L --proto =https --retry 3 --connect-timeout 20 -# -o "%FILE%.part" "https://www.python.org/ftp/python/3.14.11/python-3.14.11-embed-%KIND%.zip" && move /y "%FILE%.part" "%FILE%" >nul
  call :good && goto unpack
)
exit /b 1

:unpack
echo   Unpacking it...
md "%OWN%" 2>nul
"%TOOLS%\tar.exe" -xf "%FILE%" -C "%OWN%" || exit /b 1
"%PYTHON%" -c "import ssl, sqlite3" || exit /b 1
del /q "%FILE%"
>"%OWN%\ready.txt" echo Python 3.14.11 from python.org, only for Offline Sudomemo.
exit /b 0

:good
rem  The download is used only if it is exactly the file that python.org published.
set "GOT="
if exist "%FILE%" for /f "skip=1 delims=" %%H in ('%TOOLS%\certutil.exe -hashfile "%FILE%" SHA256') do if not defined GOT set "GOT=%%H"
if defined GOT set "GOT=%GOT: =%"
if /i "%GOT%"=="%SHA256%" exit /b 0
if exist "%FILE%" del /q "%FILE%"
exit /b 1

:installed
rem  That did not work, but a Python that is already installed will do, if it is new enough.
for %%P in ("py -3" "python") do (
  %%~P -c "import sys, ssl, sqlite3; sys.exit(sys.version_info < (3, 9))" >nul 2>nul && set "PYTHON=%%~P" && goto start
)
echo.
echo   The parts it needs could not be downloaded.
echo   Please check that this computer is online, then double-click the start file again.
goto problem

:start
%PYTHON% offline_sudomemo.py %* && (popd & exit /b 0)
goto problem

:packed
echo.
echo   Offline Sudomemo is still packed in its .zip file.
echo   Close this window, right-click the .zip file and choose "Extract All...".
echo   Then double-click the start file in the folder that opens.
goto problem

:readonly
echo.
echo   Windows does not allow changes in this folder. Move the whole Offline Sudomemo folder
echo   somewhere else, for example to your Documents, and start it from there.

:problem
echo.
pause
exit /b 1
