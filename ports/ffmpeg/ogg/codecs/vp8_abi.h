/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OGG_VP8_H
#define VIVE_OGG_VP8_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_ogg_vp8_identify(uint64_t context, uint64_t width, uint64_t height, uint64_t a,
                              uint64_t b, uint64_t rate, uint64_t scale);
bool ff_vive_ogg_vp8_comment(uint64_t context, const uint8_t *data, size_t size);
bool ff_vive_ogg_vp8_warning(uint64_t context, uint64_t kind, uint64_t major, uint64_t minor);

bool vive_ogg_vp8_read(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_ogg_vp8_position(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_ogg_vp8_timing(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                         uint64_t *);
#endif
