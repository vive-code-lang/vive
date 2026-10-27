#!/bin/sh
set -eu
core=$(realpath "$1")
out=$(realpath -m "$2")
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mkdir "$out"
"$core/.lake/build/bin/nativeC" export "$src/session.vive" session vive_typed_session \
    --trust-foreign-module "$src/stdio.vive" > "$out/session.c"
"${CC:-cc}" -std=c11 -O2 -I"$core/runtime" "$out/session.c" "$src/transport.c" "$src/../bootstrap_journal/records.c" -o "$out/typed-client"
