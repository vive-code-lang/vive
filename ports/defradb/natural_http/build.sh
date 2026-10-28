#!/bin/sh
set -eu
core=$(realpath "$1")
out=$(realpath -m "$2")
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mkdir "$out"
export VIVE_STDLIB="$src/../../../core/std"
"$core/.lake/build/bin/nativeC" export "$src/request.vive" natural_http_request vive_natural_http_request > "$out/request.c"
"$core/.lake/build/bin/nativeC" export "$src/request.vive" natural_http_stock_request vive_natural_http_stock_request > "$out/stock.c"
"$core/.lake/build/bin/nativeC" export "$src/response.vive" natural_http_response vive_natural_http_response > "$out/response.c"
"${CC:-cc}" -std=c11 -O2 -fPIC -shared -I"$src/../../../core/runtime" "$out/request.c" "$out/stock.c" "$out/response.c" "$src/socket.c" -o "$out/libnatural-http.so"
