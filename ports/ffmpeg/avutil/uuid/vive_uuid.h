/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_UUID_H
#define VIVE_AVUTIL_UUID_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_ff_uuid_decode(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t);
bool vive_ff_uuid_encode(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t);
#endif
