#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
set -eu
core=$1
out=$2
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mkdir -p "$out"
export VIVE_STDLIB="$src/../../../core/std"
for entry in rest_mutation_reply rest_reject rest_create_conflict; do
    "$core/.lake/build/bin/nativeC" export "$src/reply.vive" "$entry" "vive_$entry" > "$out/$entry.c"
done
"$core/.lake/build/bin/nativeC" export "$src/scalar_error.vive" rest_scalar_error vive_rest_scalar_error > "$out/rest_scalar_error.c"
"$core/.lake/build/bin/nativeC" export "$src/batch_reply.vive" rest_batch_ids vive_rest_batch_ids > "$out/rest_batch_ids.c"
"${CC:-clang}" -std=c11 -O2 -fPIC -shared -I"$src/../../../core/runtime" \
    "$out/rest_mutation_reply.c" "$out/rest_reject.c" "$out/rest_scalar_error.c" \
    "$out/rest_create_conflict.c" "$out/rest_batch_ids.c" -o "$out/librest_reply.so"
