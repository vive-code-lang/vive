// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_DEFRADB_REST_POINT_PLAN_H
#define VIVE_DEFRADB_REST_POINT_PLAN_H

#include "../natural_graphql_point/point.h"
#include <stdio.h>

struct collection;
struct registry;

struct point_name {
    const uint8_t *data;
    size_t size;
};

struct point_field {
    struct point_name response, source;
    uint16_t ordinal;
    uint8_t has_conflict;
    uint32_t next_variant; // Exclusive run end in a permutation of 16-bit ordinals.
    uint64_t selection;
};

struct point_plan {
    const uint8_t *doc;
    uint8_t flags;
    uint64_t offset, limit;
    struct point_name response, source, window_errors;
    struct collection *collection;
    struct point_field *fields;
    size_t field_count;
};

enum point_plan_status {
    POINT_PLAN_VALID,
    POINT_PLAN_UNSUPPORTED,
    POINT_PLAN_INTERNAL
};

// Names borrow the checked request bytes. The caller owns the field array.
bool point_plan_open(struct point_plan *plan, const uint8_t *frames, size_t size);

// Pass either the directory registry or its one configured collection in fixed.
// A valid result with errors emits complete comma-separated JSON objects. The
// caller must not read a document when error_count is nonzero.
enum point_plan_status point_plan_validate(struct point_plan *plan,
                                          struct registry *registry,
                                          struct collection *fixed,
                                          FILE *errors, size_t *error_count);

#endif
