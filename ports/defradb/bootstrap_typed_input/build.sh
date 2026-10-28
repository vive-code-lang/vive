#!/bin/sh
set -eu
core=$(realpath "$1")
out=$(realpath -m "$2")
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cc=${CC:-clang}
mkdir "$out"
: > "$out/empty.metadata"
gen="$out/generated"
"$core/.lake/build/bin/nativeOwn" "$src/observe.vive" "$src/document.api" "$out/empty.metadata" "$gen"
"$cc" -std=c11 -O2 -I"$core/runtime" "$gen/geometry.c" -o "$out/geometry"
"$out/geometry" > "$gen/geometry.txt"
python3 -B "$core/tools/host_owned/render_rust.py" --thread-neutral-provider "$gen/manifest.json" "$gen/geometry.txt" "$gen/api.rs"
for c in "$gen"/*.c; do
    case "$c" in */geometry.c) continue ;; esac
    "$cc" -std=c11 -O2 -I"$core/runtime" -c "$c" -o "${c%.c}.o"
done
ar rcs "$out/libvive_host_owned.a" "$gen"/*.o
VIVE_HOST_OWNED_API="$gen/api.rs" "${RUSTC:-rustc}" --edition=2024 -O -C "linker=$cc" "$src/client.rs" -L "native=$out" -l static=vive_host_owned -o "$out/field-input"
