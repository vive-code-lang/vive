#!/bin/sh
set -eu

actual=$(printf 'collection 0\ninsert 0 0 0 97\nupdate 0 0 0 123\000 extra\nget 0 0 1\n' | "$1")
expected=$(printf 'ok\nok\ninvalid\nvalue 97\n')
if [ "$actual" != "$expected" ]; then
    printf 'unexpected responses\n%s\n' "$actual" >&2
    exit 1
fi
