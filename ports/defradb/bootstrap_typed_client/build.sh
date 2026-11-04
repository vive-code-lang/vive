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
"$core/.lake/build/bin/nativeC" export "$src/session.vive" session vive_typed_session \
    --trust-foreign-module "$src/stdio.vive" > "$out/session.c"
"$core/.lake/build/bin/nativeC" export "$src/../bootstrap_journal/typed_record.vive" typed_record vive_typed_record > "$out/typed-record.c"
"${CC:-clang}" -std=c11 -O2 -I"$out/blockstore" -I"$src/../../../core/runtime" \
    "$out/session.c" "$out/typed-record.c" "$src/transport.c" "$src/canonical_transport.c" "$store/counter_command.c" \
    "$out/snapshot/snapshot_begin.c" "$out/snapshot/snapshot_step.c" "$out/snapshot/snapshot_result.c" "$snapshot/snapshot.c" \
    "$out/blockstore/store_admit.c" "$out/blockstore/store_body.c" "$out/blockstore/store_latest.c" "$out/blockstore/store_pn_admit.c" "$out/blockstore/store_pn_state.c" \
    "$store/store.c" "$src/../bootstrap_journal/records.c" -o "$out/typed-client"
