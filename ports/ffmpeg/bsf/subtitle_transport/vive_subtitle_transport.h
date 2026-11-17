/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SUBTITLE_TRANSPORT_H
#define VIVE_SUBTITLE_TRANSPORT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_caption_rate(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_caption_layout(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_caption_encode(const uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_caption_decode(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_pgs_merge(uint64_t, const uint8_t *, size_t, uint8_t *, size_t,
                    uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_pgs_input_flags(uint64_t, uint64_t);
bool ff_vive_pgs_copy_props(uint64_t);
bool ff_vive_pgs_append(uint64_t, uint64_t);
bool ff_vive_pgs_release_input(uint64_t);
bool ff_vive_pgs_advance(uint64_t, uint64_t);
bool ff_vive_pgs_emit(uint64_t, uint64_t, uint64_t);
bool ff_vive_pgs_parse_warning(uint64_t);
#endif
