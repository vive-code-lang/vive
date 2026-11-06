#!/bin/sh
set -eu
core=$(realpath "$1")
out=$(realpath -m "$2")
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mkdir "$out"
export VIVE_STDLIB="$src/../../../core/std"
store="$src/../natural_blockstore"
"$store/build.sh" "$core" "$out/blockstore"
snapshot="$src/../natural_snapshot"
"$snapshot/emit.sh" "$core" "$out/snapshot"
exporter="$core/.lake/build/bin/nativeC"
"$exporter" export-many "$src/session.vive" "$out" session vive_typed_session session_apply vive_typed_apply \
    --trust-foreign-module "$src/stdio.vive"
"$exporter" export "$src/../bootstrap_journal/typed_record.vive" typed_record vive_typed_record > "$out/typed-record.c"
cc=${CC:-clang}
mkdir "$out/objects"
for source in "$out/vive_typed_apply.c" "$src/canonical_session.c" "$src/canonical_transport.c" \
    "$out/snapshot/"*.c "$snapshot/snapshot.c" "$out/blockstore/"*.c "$store/store.c" "$src/../bootstrap_journal/records.c"; do
    name=$(basename "$source" .c)
    "$cc" -std=c11 -O2 -I"$out" -I"$out/blockstore" -I"$core/runtime" -c "$source" -o "$out/objects/$name.o"
done
"${AR:-ar}" rcs "$out/libtyped.a" "$out/objects/"*.o
"$cc" -std=c11 -O2 -I"$core/runtime" "$out/vive_typed_session.c" "$out/typed-record.c" \
    "$src/transport.c" "$store/counter_command.c" "$out/libtyped.a" -o "$out/typed-client"
