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
python3 "$src/point_provider.py" "$core" "$out"
"$exporter" export "$port/natural_schema/sdl.vive" natural_sdl_declaration vive_natural_sdl_declaration > "$out/declaration.c"
"$exporter" export-many "$src/schema.vive" "$out" rest_schema vive_rest_schema \
    natural_schema_version_order vive_natural_schema_version_order
"$exporter" export "$port/natural_json/document.vive" natural_json_command vive_natural_json_command > "$out/command.c"
"$exporter" export "$port/natural_json/batch.vive" natural_json_batch_members vive_natural_json_batch_members > "$out/batch_members.c"
"$exporter" export "$port/natural_json/syntax_error.vive" natural_json_syntax_error vive_natural_json_syntax_error > "$out/syntax_error.c"
"$exporter" export "$port/natural_json/field_error.vive" natural_json_field_error vive_natural_json_field_error > "$out/field_error.c"
"$exporter" export "$port/natural_json_output/document.vive" rest_document_with_visibility vive_rest_document_json_with_visibility > "$out/document.c"
"$exporter" export "$port/natural_graphql_window/window.vive" collection_window vive_graphql_collection_window > "$out/collection_window.c"
"$port/natural_rest/build.sh" "$core" "$out/policy"
"$port/natural_collection_metadata/build.sh" "$core" "$out/collection"
"${CC:-clang}" -std=c11 -O2 -I"$out" -I"$port/../../core/runtime" "$src/server.c" "$src/registry.c" "$src/graphql.c" "$out/libvive_point.a" "$out/collection_window.c" \
    "$out/vive_rest_schema.c" "$out/vive_natural_schema_version_order.c" "$out/declaration.c" \
    "$out/command.c" "$out/batch_members.c" "$out/field_error.c" "$out/syntax_error.c" "$out/document.c" "$out/collection/"*.c \
    "$out/policy/rest_mutation_reply.c" "$out/policy/rest_reject.c" "$out/policy/rest_scalar_error.c" \
    "$out/policy/rest_create_conflict.c" "$out/policy/rest_batch_ids.c" \
    "$out/client/libtyped.a" -L"$out/http" -Wl,-rpath,'$ORIGIN/http' -lnatural-http -o "$out/natural-rest-server"
