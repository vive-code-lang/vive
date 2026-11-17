/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_HMAC_H
#define VIVE_AVUTIL_HMAC_H
#include "engine_abi.h"

bool ff_vive_hmac_record_new(uint64_t *record);
bool ff_vive_hmac_record_bind(uint64_t record, uint64_t family, uint64_t width, uint64_t state);
bool vive_hmac_open(uint64_t algorithm, uint64_t *record);
bool vive_hmac_init(uint64_t family, uint64_t state, uint64_t width,
                    const uint8_t *key, size_t length, uint8_t *outer, size_t capacity,
                    uint8_t *scratch, size_t space);
bool vive_hmac_final(uint64_t family, uint64_t state, uint64_t width,
                     const uint8_t *outer, size_t capacity, uint8_t *dst, size_t space, uint64_t *written);
#endif
