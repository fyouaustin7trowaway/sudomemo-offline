#!/bin/sh
# Starts Offline Sudomemo. If this computer has no suitable Python, the first start downloads one into the folder
# "program". Nothing is installed on this computer: delete this whole folder and everything is gone.
# If a double-click does not work: open a terminal, type  sh  and a space, drag this file into it and press Return.

stop() {
  printf '\n  %s\n\n  Press Return to close. ' "$1"
  read -r _
  exit 1
}

cd "$(dirname "$0")/program" 2>/dev/null && [ -f offline_sudomemo.py ] ||
  stop 'Please unpack the whole .zip first, then start Offline Sudomemo from the unpacked folder.'

fits() { "$1" -c 'import sys, ssl, sqlite3; sys.exit(sys.version_info < (3, 9))' >/dev/null 2>&1; }

system=$(uname -s)
case "$system $(uname -m)" in
  'Darwin arm64') kind=aarch64-apple-darwin sum=31560ea435133f1f81691492e56a84471e618ce242a835eb87e24c79c57c993c ;;
  'Darwin x86_64') kind=x86_64-apple-darwin sum=9e108fdb39f20ebcd1e618c3ece8d34e9b98731429e5f81729c867e94604b191 ;;
  'Linux aarch64') kind=aarch64-unknown-linux-gnu sum=0d5e1d3b73331d78d11d2d8653f20fb6efb1ac2fac62845cd7fdd87dc2da2758 ;;
  'Linux x86_64') kind=x86_64-unknown-linux-gnu sum=af8720bd1e0d71d84f3da6cbf0d8ac93fc1bc381e868f173c880a3f134bd0b19 ;;
  *) kind=other sum= ;;
esac
own="runtime/$kind/python/bin/python3" python=
[ -f "runtime/$kind/ready.txt" ] && fits "$own" && python=$own
for candidate in python3 python; do
  [ -n "$python" ] && break
  # Without Apple's developer tools, a Mac's own python3 does nothing but ask to install them.
  [ "$system $(command -v "$candidate")" = 'Darwin /usr/bin/python3' ] && ! xcode-select -p >/dev/null 2>&1 && continue
  fits "$candidate" && python=$candidate
done

if [ -z "$python" ] && [ -n "$sum" ]; then
  printf '\n  Welcome to Offline Sudomemo!\n\n  This is the first start on this computer, so the parts it needs are downloaded now.\n'
  printf '  That happens only once. Everything stays inside this folder, and nothing is installed.\n\n'
  work="runtime/setup-$$"
  mkdir -p "$work" 2>/dev/null ||
    stop 'This folder cannot be changed. Move the whole Offline Sudomemo folder somewhere else and start it from there.'
  file="$work/python.tar.gz"
  address="https://github.com/astral-sh/python-build-standalone/releases/download/20261215/cpython-3.14.11%2B20261215-$kind-install_only_stripped.tar.gz"
  if command -v curl >/dev/null 2>&1; then
    curl -f -L --retry 3 --connect-timeout 20 -# -o "$file" "$address"
  else
    wget -O "$file" "$address"
  fi
  # The download is used only if it is exactly the file that was published.
  if command -v sha256sum >/dev/null 2>&1; then got=$(sha256sum "$file" 2>/dev/null)
  else got=$(shasum -a 256 "$file" 2>/dev/null); fi
  if [ "${got%% *}" = "$sum" ] && tar -xzf "$file" -C "$work" && fits "$work/python/bin/python3"; then
    rm "$file"
    echo 'Python 3.14.11 from python-build-standalone, only for Offline Sudomemo.' >"$work/ready.txt"
    [ -f "runtime/$kind/ready.txt" ] || { rm -rf "runtime/$kind"; mv "$work" "runtime/$kind"; }
    python=$own
  fi
  rm -rf "$work"
fi
[ -n "$python" ] ||
  stop 'The parts it needs could not be downloaded. Please check that this computer is online, then start it again.'

OFFLINE_SUDOMEMO_STARTER=1 "$python" offline_sudomemo.py "$@" || stop 'Offline Sudomemo stopped because of the problem above.'
