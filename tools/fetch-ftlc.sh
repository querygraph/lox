#!/bin/sh
# Fetch the pinned FTLC compiler for Lox.
set -eu

version=0.4.24
out=${1:?expected output path}
platform=$(uname -s)-$(uname -m)
case "$platform" in
    Linux-x86_64)
        asset=ftlc-x64-linux
        sha=7244508f1d3121e284c6c90a952976ba20c1e3168bf7337dc977af154bb9aa7c ;;
    Linux-aarch64|Linux-arm64)
        asset=ftlc-a64-linux
        sha=c91b2f2d789e79cff9bae140614f37d9e2641e571e46a59a38cf5e75c5c6ee5b ;;
    Darwin-arm64)
        asset=ftlc-a64-macos
        sha=ad6154a6b9c12f1acf630baf93380d8ee3db23deed4c40e633043ec2fb453ada ;;
    *)
        echo "No pinned FTLC for $platform. Set FTLC to a local compiler." >&2
        exit 1 ;;
esac

tmp=$(mktemp "$out.tmp.XXXXXX")
trap 'rm -f "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
curl -q -fsSL --proto '=https' --proto-redir '=https' --retry 3 --connect-timeout 15 \
    -o "$tmp" "https://github.com/rysana-os/ftlc/releases/download/$version/$asset"
if command -v sha256sum >/dev/null; then
    actual=$(sha256sum < "$tmp")
else
    actual=$(shasum -a 256 < "$tmp")
fi
if [ "${actual%% *}" != "$sha" ]; then
    echo "SHA-256 mismatch for $asset $version" >&2
    exit 1
fi
chmod 755 "$tmp"
mv -f "$tmp" "$out"
