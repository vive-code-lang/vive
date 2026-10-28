// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_DEFRADB_NATURAL_COLLECTION_METADATA_H
#define VIVE_DEFRADB_NATURAL_COLLECTION_METADATA_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum {
    NATURAL_COLLECTION_METADATA_BYTES = 2048,
    NATURAL_COLLECTION_METADATA_WORK = 1618
};

bool vive_natural_collection_metadata(const uint8_t *sdl, size_t sdl_len,
                                      const uint8_t *selector, size_t selector_len,
                                      uint64_t has_name, uint8_t *json, size_t json_cap,
                                      uint8_t *work, size_t work_cap,
                                      uint64_t *status, uint64_t *written);

#endif
