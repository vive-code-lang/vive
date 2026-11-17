/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_XWD_H
#define VIVE_XWD_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
bool vive_xwd_scan(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                   uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_xwd_write_header(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_xwd_write_palette(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_xwd_read_palette(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_xwd_decode_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_xwd_encode_row(const uint8_t *, size_t, uint8_t *, size_t);
#endif
#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY) && defined(VIVE_XWD_DECODER_HOST)
static inline bool ff_xwd_dimensions(uint64_t job, uint64_t w, uint64_t h, uint64_t *code);
static inline bool ff_xwd_format(uint64_t job, uint64_t tag);
static inline bool ff_xwd_get_frame(uint64_t job, uint64_t *code);
static inline bool ff_xwd_output(uint64_t job, uint64_t width, uint64_t h, uint64_t indexed);
static inline bool ff_xwd_read_map(uint64_t job, uint64_t head, uint64_t count);
static inline bool ff_xwd_read_row(uint64_t job, uint64_t y, uint64_t at, uint64_t pitch, uint64_t reverse);
static inline bool ff_xwd_publish_frame(uint64_t job);
static inline bool ff_xwd_discard_frame(uint64_t job);
#endif
#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY) && defined(VIVE_XWD_ENCODER_HOST)
static inline bool ff_xwd_input(uint64_t job, uint64_t active, uint64_t h, uint64_t indexed);
static inline bool ff_xwd_get_packet(uint64_t job, uint64_t count, uint64_t *code);
static inline bool ff_xwd_put_header(uint64_t job, uint64_t w, uint64_t h, uint64_t tag, uint64_t pitch);
static inline bool ff_xwd_put_map(uint64_t job, uint64_t tag);
static inline bool ff_xwd_put_row(uint64_t job, uint64_t y, uint64_t at, uint64_t pitch);
static inline bool ff_xwd_publish_packet(uint64_t job);
static inline bool ff_xwd_discard_packet(uint64_t job);
#endif
