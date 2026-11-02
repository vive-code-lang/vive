/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef PRORES_AW_VIVE_H
#define PRORES_AW_VIVE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_aw_configure(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aw_frame_header(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aw_slice_header(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aw_picture_header(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_aw_store_size(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_aw_gather(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aw_coefficients(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aw_alpha(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY)
static inline bool ff_aw_dct(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_aw_input(uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_aw_acquire(uint64_t, uint64_t, uint64_t *);
static inline bool ff_aw_header(uint64_t, uint64_t);
static inline bool ff_aw_gather(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_aw_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_aw_alpha(uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_aw_slice_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_aw_picture_header(uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_aw_store(uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_aw_publish(uint64_t, uint64_t);
static inline bool ff_aw_discard(uint64_t);
#endif
#endif
