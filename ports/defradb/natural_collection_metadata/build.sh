#!/bin/sh
set -eu
core=$(realpath "$1")
out=$(realpath -m "$2")
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mkdir "$out"
export VIVE_STDLIB="$src/../../../core/std"
"$core/.lake/build/bin/nativeC" export "$src/metadata.vive" natural_collection_metadata vive_natural_collection_metadata > "$out/metadata.c"
"${CC:-cc}" -std=c11 -O2 -fPIC -shared -I"$src/../../../core/runtime" "$out/metadata.c" -o "$out/libcollection_metadata.so"
