/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_HDRPLUS_H
#define VIVE_FFMPEG_HDRPLUS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "fields.h"

bool vive_hdrplus_transfer(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_hdrplus_size(uint64_t, uint64_t *);
#define HP_DECLARE(name, owner, type, member) \
bool ff_vive_hp_get_##name(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *); \
bool ff_vive_hp_set_##name(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
HDRPLUS_FIELDS(HP_DECLARE)
#undef HP_DECLARE
#endif
