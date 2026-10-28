// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_DEFRADB_CBOR_READ_H
#define VIVE_DEFRADB_CBOR_READ_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_cbor_read_head(const uint8_t *, size_t, uint64_t at,
                         uint64_t *major, uint64_t *argument, uint64_t *next);
bool vive_cbor_item_end(const uint8_t *, size_t, uint64_t at, uint64_t *end);
bool vive_cbor_map_value(const uint8_t *, size_t, uint64_t at,
                         const uint8_t *key, size_t key_len, uint64_t *start, uint64_t *end);
bool vive_cbor_array_value(const uint8_t *, size_t, uint64_t at, uint64_t index,
                           uint64_t *start, uint64_t *end);
bool vive_cbor_embedded_value(const uint8_t *, size_t, uint64_t at,
                              uint64_t *start, uint64_t *end);
bool vive_cbor_link_frame(const uint8_t *, size_t, uint64_t at,
                          uint64_t *start, uint64_t *length);

#endif
