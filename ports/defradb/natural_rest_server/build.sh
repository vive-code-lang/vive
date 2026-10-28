#!/bin/sh
set -eu
core=$(realpath "$1")
out=$(realpath -m "$2")
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
port=$(dirname "$src")
mkdir "$out"
"$port/bootstrap_typed_client/build.sh" "$core" "$out/client"
"$port/natural_http/build.sh" "$core" "$out/http"
export VIVE_STDLIB="$port/../../core/std"
exporter="$core/.lake/build/bin/nativeC"
"$exporter" export "$src/schema.vive" rest_schema vive_rest_schema > "$out/schema.c"
"$exporter" export "$port/natural_json/document.vive" natural_json_command vive_natural_json_command > "$out/command.c"
"$exporter" export "$port/natural_json/syntax_error.vive" natural_json_syntax_error vive_natural_json_syntax_error > "$out/syntax_error.c"
"$exporter" export "$port/natural_json/field_error.vive" natural_json_field_error vive_natural_json_field_error > "$out/field_error.c"
"$exporter" export "$port/natural_json_output/document.vive" rest_document_with_visibility vive_rest_document_json_with_visibility > "$out/document.c"
"$port/natural_rest/build.sh" "$core" "$out/policy"
"$port/natural_collection_metadata/build.sh" "$core" "$out/collection"
"${CC:-cc}" -std=c11 -O2 -I"$port/../../core/runtime" "$src/server.c" "$src/registry.c" \
    "$out/schema.c" "$out/command.c" "$out/field_error.c" "$out/syntax_error.c" "$out/document.c" "$out/collection/"*.c \
    "$out/policy/rest_mutation_reply.c" "$out/policy/rest_reject.c" "$out/policy/rest_scalar_error.c" \
    -L"$out/http" -Wl,-rpath,'$ORIGIN/http' -lnatural-http -o "$out/natural-rest-server"
