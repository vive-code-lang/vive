/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_DOVI_METADATA_H
#define VIVE_AVUTIL_DOVI_METADATA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_dovi_metadata_allocate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dovi_metadata_level(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
