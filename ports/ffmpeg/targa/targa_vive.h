/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef TARGA_VIVE_H
#define TARGA_VIVE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_tga_palette(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_tga_pixels(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_tga_encodable(uint64_t, uint64_t);
bool vive_tga_encode_packet(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_tga_y216_row(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_tga_writable(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_tga_readable(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_tga_disjoint(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_tga_rows_relation(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif

#ifdef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
#ifdef VIVE_TGA_DECODE
static inline bool ff_tga_notice(uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_tga_format(uint64_t, uint64_t);
static inline bool ff_tga_dimensions(uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_tga_acquire(uint64_t, uint64_t *);
static inline bool ff_tga_palette(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_tga_pixels(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_tga_publish(uint64_t);
static inline bool ff_tga_discard(uint64_t);
#endif
#ifdef VIVE_TGA_ENCODE
static inline bool ff_tga_allocate(uint64_t, uint64_t, uint64_t *);
static inline bool ff_tga_encode(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_tga_packet_publish(uint64_t, uint64_t, uint64_t);
static inline bool ff_tga_packet_discard(uint64_t);
#endif
#ifdef VIVE_TGA_Y216
static inline bool ff_y216_short(uint64_t);
static inline bool ff_y216_acquire(uint64_t, uint64_t *);
static inline bool ff_y216_bind(uint64_t, uint64_t, uint64_t);
static inline bool ff_y216_row(uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_y216_publish(uint64_t);
static inline bool ff_y216_discard(uint64_t);
#endif
#endif
