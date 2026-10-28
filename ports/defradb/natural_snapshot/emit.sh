#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
set -eu
core=$1
out=$2
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mkdir -p "$out"
export VIVE_STDLIB="$src/../../../core/std"
for name in snapshot_begin snapshot_step snapshot_result; do
    "$core/.lake/build/bin/nativeC" export "$src/snapshot.vive" "$name" "vive_$name" > "$out/$name.c"
done
