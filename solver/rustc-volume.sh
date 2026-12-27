#!/bin/bash
# macOS 可以打开 /.vol/卷号/文件号，realpath 却不能单独打开中间的卷号。
# Cargo 将在读取增量依赖表时调用 realpath。这里让 Cargo 每次重新编译。
set -eu
compiler=$1
shift
args=()
for arg in "$@"; do
    case $arg in
        --emit=dep-info,*) arg="--emit=${arg#--emit=dep-info,}" ;;
    esac
    args+=("$arg")
done
exec "$compiler" "${args[@]}"
