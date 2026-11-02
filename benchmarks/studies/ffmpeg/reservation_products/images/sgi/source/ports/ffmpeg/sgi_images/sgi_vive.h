/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SGI_H
#define VIVE_SGI_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
bool vive_sgi_dimensions(uint64_t, uint64_t);
bool vive_sgi_start_image(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sgi_decode_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sgi_encode_row(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY) && defined(VIVE_SGI_DECODER_HOST)
static inline bool ff_sgi_get_frame(uint64_t job, uint64_t w, uint64_t h, uint64_t channels, uint64_t unit, uint64_t *code);
static inline bool ff_sgi_output(uint64_t job, uint64_t p, uint64_t host, uint64_t width, uint64_t height);
static inline bool ff_sgi_decode_row(uint64_t job, uint64_t p, uint64_t y, uint64_t index, uint64_t rows, uint64_t unit, uint64_t rle);
static inline bool ff_sgi_publish_frame(uint64_t job);
static inline bool ff_sgi_discard_frame(uint64_t job);
#endif
#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY) && defined(VIVE_SGI_ENCODER_HOST)
static inline bool ff_sgi_input(uint64_t job, uint64_t active, uint64_t height);
static inline bool ff_sgi_get_packet(uint64_t job, uint64_t capacity, uint64_t scratch, uint64_t *code);
static inline bool ff_sgi_header(uint64_t job, uint64_t w, uint64_t h, uint64_t channels, uint64_t unit, uint64_t rle);
static inline bool ff_sgi_encode_row(uint64_t job, uint64_t y, uint64_t at, uint64_t w, uint64_t unit, uint64_t channels, uint64_t z, uint64_t little, uint64_t packed, uint64_t index, uint64_t rows, uint64_t *after);
static inline bool ff_sgi_publish_packet(uint64_t job, uint64_t size);
static inline bool ff_sgi_discard_packet(uint64_t job);
#endif
