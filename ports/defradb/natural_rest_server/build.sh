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
"$exporter" export-local "$port/natural_graphql_point/plan_wire.vive" \
    point_plan_header vive_point_plan_header point_plan_field vive_point_plan_field \
    point_plan_event vive_point_plan_event point_alias_group vive_point_alias_group \
    point_conflict_pair vive_point_conflict_pair > "$out/plan_wire.inc"
"$exporter" export "$port/natural_schema/sdl.vive" natural_sdl_declaration vive_natural_sdl_declaration > "$out/declaration.c"
"$exporter" export-many "$src/schema.vive" "$out" rest_schema vive_rest_schema \
    natural_schema_version_order vive_natural_schema_version_order
"$exporter" export "$port/natural_json/document.vive" natural_json_command vive_natural_json_command > "$out/command.c"
"$exporter" export "$port/natural_json/batch.vive" natural_json_batch_members vive_natural_json_batch_members > "$out/batch_members.c"
"$exporter" export "$port/natural_json/syntax_error.vive" natural_json_syntax_error vive_natural_json_syntax_error > "$out/syntax_error.c"
"$exporter" export "$port/natural_json/field_error.vive" natural_json_field_error vive_natural_json_field_error > "$out/field_error.c"
"$exporter" export "$port/natural_json_output/document.vive" rest_document_with_visibility vive_rest_document_json_with_visibility > "$out/document.c"
"$exporter" export "$port/natural_graphql_point/request.vive" natural_graphql_point_request vive_graphql_point_request > "$out/point_request.c"
"$exporter" export-many "$port/natural_graphql_point/point.vive" "$out" \
    point_field vive_graphql_point_field point_value vive_graphql_point_value point_scan_stream vive_graphql_point_scan_stream
"$exporter" export-many "$port/natural_graphql_point/errors.vive" "$out" \
    point_unknown vive_point_unknown point_conflict vive_point_conflict point_int_error vive_point_int_error
"$exporter" export "$port/natural_graphql_point/row_window.vive" point_window_list vive_point_window_list > "$out/point_window_list.c"
"$exporter" export "$port/natural_graphql_window/window.vive" collection_window vive_graphql_collection_window > "$out/collection_window.c"
"$port/natural_rest/build.sh" "$core" "$out/policy"
"$port/natural_collection_metadata/build.sh" "$core" "$out/collection"
"${CC:-clang}" -std=c11 -O2 -I"$out" -I"$port/../../core/runtime" "$src/server.c" "$src/registry.c" "$src/graphql.c" "$src/point_plan.c" \
    "$out/point_request.c" "$out/vive_graphql_point_field.c" "$out/vive_graphql_point_value.c" \
    "$out/vive_graphql_point_scan_stream.c" "$out/vive_point_unknown.c" "$out/vive_point_conflict.c" \
    "$out/vive_point_int_error.c" "$out/point_window_list.c" "$out/collection_window.c" \
    "$out/vive_rest_schema.c" "$out/vive_natural_schema_version_order.c" "$out/declaration.c" \
    "$out/command.c" "$out/batch_members.c" "$out/field_error.c" "$out/syntax_error.c" "$out/document.c" "$out/collection/"*.c \
    "$out/policy/rest_mutation_reply.c" "$out/policy/rest_reject.c" "$out/policy/rest_scalar_error.c" \
    "$out/policy/rest_create_conflict.c" "$out/policy/rest_batch_ids.c" \
    "$out/client/libtyped.a" -L"$out/http" -Wl,-rpath,'$ORIGIN/http' -lnatural-http -o "$out/natural-rest-server"
