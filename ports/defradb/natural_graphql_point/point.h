// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_NATURAL_GRAPHQL_POINT_H
#define VIVE_NATURAL_GRAPHQL_POINT_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum {
    VIVE_POINT_DOC_ID = 0, VIVE_POINT_FIRST = 1, VIVE_POINT_SECOND = 2,
    VIVE_POINT_UNKNOWN = 3, VIVE_POINT_DELETED = 4, VIVE_POINT_TYPENAME = 5
};

// A well-formed layout returns true. Selection 3 means this bounded lookup
// found no declared scalar or supported built-in. The caller gates other built-ins.
// The layout is the natural binding after its opcode, in declaration order.
bool vive_graphql_point_field(const uint8_t *layout, size_t layout_len,
    const uint8_t *name, size_t name_len, uint64_t *selection);

// Select the next live (0) or deleted (1) head. An empty span is exhausted.
bool vive_graphql_point_scan_stream(const uint8_t *live, size_t live_len,
    const uint8_t *retired, size_t retired_len, uint64_t *stream);

// Pass a nonempty op29 payload after its reason and a resolved selection.
// The host decides whether a retained row is visible. This writes only the
// JSON value at 'at' and returns its exclusive end. Omitted and CBOR-null
// slots both emit null. _deleted reads the stored flag, and __typename uses
// the supplied collection name. Discard partial output if the call returns false.
bool vive_graphql_point_value(const uint8_t *layout, size_t layout_len,
    const uint8_t *collection, size_t collection_len, const uint8_t *doc, size_t doc_len, const uint8_t *row, size_t row_len,
    uint64_t selection, uint8_t *out, size_t out_cap, uint64_t at, uint64_t *next);

#endif
