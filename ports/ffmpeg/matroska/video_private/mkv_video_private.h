/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_VIDEO_PRIVATE_H
#define VIVE_MKV_VIDEO_PRIVATE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mkv_qt_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_mkv_qt_prepend(uint8_t *, size_t, uint64_t);
bool vive_mkv_qt_descriptor(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_mkv_video_private_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                 uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);

bool ff_vive_mkv_vp_expand(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_vp_lookup(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_vp_offset(uint64_t, uint64_t);
bool ff_vive_mkv_vp_palette(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_vp_qt(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mkv_vp_qt_depth(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_vp_set_tag(uint64_t, uint64_t);
bool ff_vive_mkv_vp_shift(uint64_t, uint64_t);
bool ff_vive_mkv_vp_size(uint64_t, uint64_t);
bool ff_vive_mkv_vp_tag(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_vp_unknown(uint64_t, uint64_t);
bool ff_vive_mkv_vp_vfw(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
