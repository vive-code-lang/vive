// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_DEFRADB_NATURAL_JSON_H
#define VIVE_DEFRADB_NATURAL_JSON_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_natural_json_command(const uint8_t *bind, size_t bind_len,
                               const uint8_t *doc_id, size_t doc_id_len,
                               const uint8_t *json, size_t json_len,
                               uint8_t *work, size_t work_cap,
                               uint8_t *out, size_t out_cap,
                               uint64_t *written);

bool vive_natural_json_batch_members(const uint8_t *json, size_t json_len,
                                     uint8_t *work, size_t work_cap,
                                     uint8_t *spans, size_t spans_cap,
                                     uint64_t *is_array, uint64_t *members);

bool vive_natural_json_field_error(const uint8_t *layout, size_t layout_len,
                                   const uint8_t *json, size_t json_len, uint64_t batch_root,
                                   uint8_t *work, size_t work_cap,
                                   uint8_t *detail, size_t detail_cap,
                                   uint64_t *expected, uint64_t *actual, uint64_t *detail_len);

#endif
