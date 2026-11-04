#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
set -eu
core=$1
out=$2
shift 2
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mkdir -p "$out"
export VIVE_STDLIB="$src/../../../core/std"
native=false
case "$#:${1-}" in
  0:) ;;
  1:--native-providers)
    native=true
    sha1="$src/../sha1"; sha256="$src/../sha256"
    set -- --use-module "$VIVE_STDLIB/crc32.vive" "$VIVE_STDLIB/native/crc32.vive" \
           --use-module "$sha1/block.vive" "$sha1/native_block.vive" \
           --use-module "$sha256/block.vive" "$sha256/native_block.vive" \
           --trust-foreign-module "$VIVE_STDLIB/native/crc32.vive" \
           --trust-foreign-module "$sha1/native_block.vive" --trust-foreign-module "$sha256/native_block.vive" ;;
  *) echo "usage: build.sh CORE OUT [--native-providers]" >&2; exit 2 ;;
esac
for entry in store_admit store_body store_latest; do
  "$core/.lake/build/bin/nativeC" export "$src/admit.vive" "$entry" "vive_$entry" "$@" > "$out/$entry.c"
done
for entry in store_pn_admit store_pn_state; do
  "$core/.lake/build/bin/nativeC" export "$src/counter.vive" "$entry" "vive_$entry" "$@" > "$out/$entry.c"
done
set -- "$out/store_admit.c" "$out/store_body.c" "$out/store_latest.c" "$out/store_pn_admit.c" "$out/store_pn_state.c" "$src/store.c" "$src/../bootstrap_journal/records.c"
if "$native"; then set -- "$@" "$VIVE_STDLIB/native/crc32.c" "$sha1/sha1_native.c" "$sha256/native.c"; fi
"${CC:-clang}" -std=c11 -O2 -fPIC -shared -I"$src/../../../core/runtime" "$@" -o "$out/libnatural_store.so"
