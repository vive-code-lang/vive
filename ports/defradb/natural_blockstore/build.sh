#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
set -eu
core=$1
out=$2
shift 2
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mkdir -p "$out"
export VIVE_STDLIB="$src/../../../core/std"
case "$#:${1-}" in
  0:) ;;
  1:--native-providers)
    sha1="$src/../sha1"; sha256="$src/../sha256"
    set -- --use-module "$VIVE_STDLIB/crc32.vive" "$VIVE_STDLIB/native/crc32.vive" \
           --use-module "$sha1/block.vive" "$sha1/native_block.vive" \
           --use-module "$sha256/block.vive" "$sha256/native_block.vive" \
           --trust-asm-module "$VIVE_STDLIB/native/crc32.vive" \
           --trust-asm-module "$VIVE_STDLIB/native/sha1.vive" --trust-asm-module "$VIVE_STDLIB/native/sha256.vive" ;;
  *) echo "usage: build.sh CORE OUT [--native-providers]" >&2; exit 2 ;;
esac
"$core/.lake/build/bin/nativeC" export-local "$src/frame.vive" \
    store_header vive_store_header store_pn_header vive_store_pn_header \
    store_block vive_store_block block_slot vive_block_slot \
    store_record_header vive_store_record_header store_counter_fields vive_store_counter_fields > "$out/store_frame.inc"
for entry in store_admit store_body store_latest; do
  "$core/.lake/build/bin/nativeC" export "$src/admit.vive" "$entry" "vive_$entry" "$@" > "$out/$entry.c"
done
for entry in store_pn_admit store_pn_state; do
  "$core/.lake/build/bin/nativeC" export "$src/counter.vive" "$entry" "vive_$entry" "$@" > "$out/$entry.c"
done
set -- "$out/store_admit.c" "$out/store_body.c" "$out/store_latest.c" "$out/store_pn_admit.c" "$out/store_pn_state.c" "$src/store.c" "$src/../bootstrap_journal/records.c"
"${CC:-clang}" -std=c11 -O2 -fPIC -shared -I"$out" -I"$src/../../../core/runtime" "$@" -o "$out/libnatural_store.so"
