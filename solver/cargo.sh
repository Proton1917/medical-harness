#!/bin/bash
# macOS 的动态库路径用冒号分隔。使用同一目录的卷号与文件号，不移动工程。
set -eu
cd "$(dirname "$0")"
mkdir -p target/tmp
export TMPDIR="$PWD/target/tmp" TMPPREFIX="$PWD/target/tmp/zsh"
if [[ $(uname -s) == Darwin && $PWD == *:* ]]; then
    volume="/.vol/$(stat -f '%d/%i' "$PWD")"
    [[ "$volume/target" -ef "$PWD/target" ]] || exit 1
    export CARGO_TARGET_DIR="$volume/target"
    export RUSTC_WRAPPER="$volume/rustc-volume.sh"
    export CARGO_INCREMENTAL=0
fi
exec cargo "$@"
