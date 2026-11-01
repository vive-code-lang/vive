#!/bin/sh
set -eu
core=$(realpath "$1")
out=$(realpath -m "$2")
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mkdir "$out"
export VIVE_STDLIB="$src/../../../core/std"
"$core/.lake/build/bin/nativeC" export "$src/metadata.vive" natural_collection_metadata vive_natural_collection_metadata > "$out/metadata.c"
for entry in catalog_lookup_kind catalog_version_missing; do
    "$core/.lake/build/bin/nativeC" export "$src/lookup.vive" "$entry" "vive_$entry" > "$out/$entry.c"
done
for entry in natural_collection_duplicate natural_collection_unknown_type natural_collection_name_conflict natural_collection_error_append natural_collection_invalid natural_collection_list_start natural_collection_list_append; do
    "$core/.lake/build/bin/nativeC" export "$src/schema_reply.vive" "$entry" "vive_$entry" > "$out/$entry.c"
done
"${CC:-clang}" -std=c11 -O2 -fPIC -shared -I"$src/../../../core/runtime" "$out"/*.c -o "$out/libcollection_metadata.so"
