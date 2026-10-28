#!/bin/sh
set -eu
core=$(cd "$1" && pwd)
out=$2
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mkdir -p "$out"
"$core/.lake/build/bin/nativeC" export "$src/session.vive" session vive_registry_session \
    --trust-foreign-module "$src/stdio.vive" > "$out/session.c"
"${CC:-clang}" -std=c11 -O2 -I"$core/runtime" "$out/session.c" "$src/console.c" "$src/journal.c" "$src/../../bootstrap_journal/records.c" -o "$out/defradb-words"
