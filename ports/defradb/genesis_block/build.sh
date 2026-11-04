#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
set -eu
core=$1
out=$2
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mkdir -p "$out"
native="$core/.lake/build/bin/nativeC"
"$native" export-local "$src/arguments.vive" i64_decimal vive_i64_decimal \
    --from "$core/std/hex.vive" hex_decode vive_hex_decode \
    --from "$core/std/ascii.vive" ascii_decimal vive_ascii_decimal \
    --from "$src/../docid/text.vive" docid_text_valid vive_docid_text_valid > "$out/arguments.inc"
for command in create update increment delete; do
    proc=document_$command
    caller=${command}_main.c
    case "$command" in
        create) proc=document_genesis; caller=main.c ;;
        increment) proc=document_counter_increment ;;
    esac
    "$native" export "$src/$command.vive" "$proc" "vive_$proc" > "$out/vive_$proc.c"
    "${CC:-clang}" -std=c11 -O2 -I"$core/runtime" -I"$out" "$out/vive_$proc.c" "$src/$caller" -o "$out/$command"
done
