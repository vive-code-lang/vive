/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OGG_OPUS_REGISTERED_H
#define VIVE_OGG_OPUS_REGISTERED_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ogg_opus_ident(const uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_ogg_opus_header(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_ogg_opus_kind(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_ogg_opus_anchor(const uint8_t *, size_t, uint64_t, const uint8_t *,
                          size_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_opus_clock(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *, uint64_t *);
#endif
