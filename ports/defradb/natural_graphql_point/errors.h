// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_NATURAL_GRAPHQL_POINT_ERRORS_H
#define VIVE_NATURAL_GRAPHQL_POINT_ERRORS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

// Both exports write one JSON {"message":...} object, without an enclosing
// array or newline. The caller appends each object in validation order.
// names is a sequence of u16le byte lengths and the corresponding name bytes.
// For unknown fields, work needs 192 bytes plus the larger of the raw message
// and 8 * (longest compared candidate length + 1). Up to 12 candidates may
// qualify, of which at most 5 appear. Additional ineligible names are allowed.
bool vive_point_unknown(const uint8_t *field, size_t field_len,
                        const uint8_t *parent, size_t parent_len,
                        const uint8_t *names, size_t names_len,
                        uint8_t *work, size_t work_cap,
                        uint8_t *out, size_t out_cap, uint64_t *written);

// Call after identifying conflicting fields or differing arguments on the same
// field. work must hold the raw conflict message.
bool vive_point_conflict(const uint8_t *alias, size_t alias_len,
                         const uint8_t *left, size_t left_len,
                         const uint8_t *right, size_t right_len,
                         uint8_t *work, size_t work_cap,
                         uint8_t *out, size_t out_cap, uint64_t *written);
// Window argument 1 is limit and 2 is offset.
bool vive_point_int_error(const uint8_t *literal, size_t literal_len, uint64_t argument, uint64_t kind,
                          uint8_t *work, size_t work_cap,
                          uint8_t *out, size_t out_cap, uint64_t *written);
// Print a flat GraphQL scalar list inside the JSON error string.
bool vive_point_window_list(const uint8_t *literal, size_t literal_len,
                            uint8_t *work, size_t work_cap,
                            uint8_t *out, size_t out_cap, uint64_t *written);
#endif
