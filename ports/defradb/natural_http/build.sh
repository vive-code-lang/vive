#!/bin/sh
set -eu
core=$(realpath "$1")
out=$(realpath -m "$2")
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mkdir "$out"
export VIVE_STDLIB="$src/../../../core/std"
"$core/.lake/build/bin/nativeC" export "$src/request.vive" natural_http_request vive_natural_http_request > "$out/request.c"
"$core/.lake/build/bin/nativeC" export "$src/request.vive" natural_http_stock_request vive_natural_http_stock_request > "$out/stock.c"
"$core/.lake/build/bin/nativeC" export "$src/request.vive" natural_http_dynamic_request vive_natural_http_dynamic_request > "$out/dynamic.c"
"$core/.lake/build/bin/nativeC" export "$src/request.vive" natural_http_query_name vive_natural_http_query_name > "$out/query_name.c"
"$core/.lake/build/bin/nativeC" export "$src/../natural_json/syntax_quote.vive" syntax_quote vive_natural_http_query_quote > "$out/query_quote.c"
"$core/.lake/build/bin/nativeC" export "$src/response.vive" natural_http_response vive_natural_http_response > "$out/response.c"
"$core/.lake/build/bin/nativeC" export "$src/response.vive" natural_http_response_header vive_natural_http_response_header > "$out/header.c"
"${CC:-clang}" -std=c11 -O2 -fPIC -shared -I"$src/../../../core/runtime" "$out/request.c" "$out/stock.c" "$out/dynamic.c" "$out/query_name.c" "$out/query_quote.c" "$out/response.c" "$out/header.c" "$src/socket.c" -o "$out/libnatural-http.so"
