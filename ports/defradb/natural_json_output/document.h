// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_NATURAL_DOCUMENT_JSON_H
#define VIVE_NATURAL_DOCUMENT_JSON_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

// Two 31-byte keys and two 64-byte strings can produce 896 bytes with Go escaping.
enum { NATURAL_DOCUMENT_JSON_BYTES = 896 };

// layout is the unframed binding after the opcode. row is the op29 payload
// after its reason, or zero bytes for an empty selection. A true result
// supplies the HTTP status and the complete JSON body including its final LF.
bool vive_rest_document_json(const uint8_t *layout, size_t layout_size,
                             const uint8_t *doc, size_t doc_size,
                             const uint8_t *row, size_t row_size,
                             uint8_t *out, size_t capacity,
                             uint64_t *status, uint64_t *written);

// Pass the inclusive op29 payload. A tombstone renders its retained fields
// when show_deleted is 1. Empty selections remain 404 for either flag.
bool vive_rest_document_json_with_visibility(
    const uint8_t *layout, size_t layout_size, const uint8_t *doc, size_t doc_size,
    const uint8_t *row, size_t row_size, uint64_t show_deleted,
    uint8_t *out, size_t capacity, uint64_t *status, uint64_t *written);

// Read the current scalar document in an already-open, bound canonical store.
bool natural_get_document_json(const uint8_t doc[40], uint8_t *out, size_t capacity,
                               unsigned *http_status, size_t *written);
bool natural_get_document_json_with_visibility(const uint8_t doc[40], bool show_deleted,
                                               uint8_t *out, size_t capacity,
                                               unsigned *http_status, size_t *written);
#endif
