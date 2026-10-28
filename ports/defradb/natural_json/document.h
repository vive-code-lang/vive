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

#endif
