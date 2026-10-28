#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
set -eu
core=$1
out=$2
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mkdir -p "$out"
emit() {
    "$core/.lake/build/bin/nativeC" export "$1" "$2" "vive_$2" > "$out/$2.c"
}
emit "$src/../genesis_block/value.vive" document_block_cid
emit "$src/edges.vive" dependency_offsets
emit "$src/order.vive" causal_order
"${CC:-clang}" -std=c11 -O2 -fPIC -shared -I"$core/runtime" \
    "$out/document_block_cid.c" "$out/dependency_offsets.c" "$out/causal_order.c" \
    -o "$out/libdefra_history.so"
