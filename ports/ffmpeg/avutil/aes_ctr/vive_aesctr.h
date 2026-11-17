/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_AESCTR_H
#define VIVE_AVUTIL_AESCTR_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vctr_encrypt(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_ctr_set(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_ctr_increment(uint8_t *, size_t, uint64_t);
#define VCTR_STREAM(name) bool vive_ctr_##name(uint8_t *, size_t, uint8_t *, size_t, \
    const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, \
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *)
VCTR_STREAM(stream);
VCTR_STREAM(context_block);
#undef VCTR_STREAM
#endif
