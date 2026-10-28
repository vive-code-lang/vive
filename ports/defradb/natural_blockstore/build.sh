#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
set -eu
core=$1
out=$2
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mkdir -p "$out"
export VIVE_STDLIB="$src/../../../core/std"
for entry in store_admit store_body store_latest; do
  "$core/.lake/build/bin/nativeC" export "$src/admit.vive" "$entry" "vive_$entry" > "$out/$entry.c"
done
for entry in store_pn_admit store_pn_state; do
  "$core/.lake/build/bin/nativeC" export "$src/counter.vive" "$entry" "vive_$entry" > "$out/$entry.c"
done
"${CC:-clang}" -std=c11 -O2 -fPIC -shared -I"$src/../../../core/runtime" "$out/store_admit.c" "$out/store_body.c" "$out/store_latest.c" "$out/store_pn_admit.c" "$out/store_pn_state.c" "$src/store.c" "$src/../bootstrap_journal/records.c" -o "$out/libnatural_store.so"
