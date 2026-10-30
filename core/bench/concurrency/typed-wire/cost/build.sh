#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
set -euo pipefail

out=${1:?pass an output directory}
mkdir -p "$out"
out=$(cd "$out" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
core=$(cd "$here/../../../.." && pwd)
source="$here/../delegate_receiver.vive"

"$core/.lake/build/bin/nativeC" export "$source" net vive_delegate \
    --trust-foreign-module "$core/std/owned_channel.vive" > "$out/delegate.c"
cc=${CC:-clang-18}
cxx=${CXX:-clang++-18}
rust=${RUSTC:-rustc}
cflags=(-O3 -std=c11 -pthread -I "$core/runtime")
"$cc" "${cflags[@]}" -c "$out/delegate.c" -o "$out/vive.o"
"$cc" "${cflags[@]}" -c "$core/runtime/owned_channel.c" -o "$out/provider.o"
"$cc" "${cflags[@]}" -c "$here/host.c" -o "$out/host.o"
"$cxx" -O3 -std=c++20 -pthread -c "$here/control.cpp" -o "$out/cpp.o"
(cd "$here" && "$rust" --edition=2021 --crate-type=staticlib -C opt-level=3 \
    -C panic=abort control.rs -o "$out/librust.a")
controls=("$out/vive.o" "$out/provider.o" "$out/cpp.o" "$out/librust.a")
"$cxx" -O3 -pthread "$out/host.o" "${controls[@]}" -ldl -lm -o "$out/handoff"

"$cc" "${cflags[@]}" -c "$here/provider_control.c" -o "$out/hand.o"
"$cc" "${cflags[@]}" -DMATCH_PROVIDER -c "$here/host.c" -o "$out/with-hand.o"
"$cxx" -O3 -pthread "$out/with-hand.o" "$out/hand.o" "${controls[@]}" -ldl -lm -o "$out/with-hand"
