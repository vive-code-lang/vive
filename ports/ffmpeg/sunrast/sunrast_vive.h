/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef SUNRAST_VIVE_H
#define SUNRAST_VIVE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_sun_layout(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_sun_read_palette(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_sun_write_header(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sun_finish(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_sun_decode_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_sun_encode_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_sun_token(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY) && defined(VIVE_SUN_DECODER)
static inline bool ff_sun_configure(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_sun_get(uint64_t, uint64_t *);
static inline bool ff_sun_frame_plane(uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_sun_writable(uint64_t, uint64_t, uint64_t *);
static inline bool ff_sun_colors(uint64_t, uint64_t);
static inline bool ff_sun_raw(uint64_t, uint64_t, uint64_t);
static inline bool ff_sun_read_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
static inline bool ff_sun_frame_publish(uint64_t);
static inline bool ff_sun_frame_drop(uint64_t);
#endif
#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY) && defined(VIVE_SUN_ENCODER)
static inline bool ff_sun_input(uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_sun_packet_get(uint64_t, uint64_t, uint64_t *);
static inline bool ff_sun_packet_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_sun_write_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
static inline bool ff_sun_write_token(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_sun_packet_finish(uint64_t, uint64_t, uint64_t);
static inline bool ff_sun_packet_publish(uint64_t, uint64_t);
static inline bool ff_sun_packet_drop(uint64_t);
#endif
#endif
