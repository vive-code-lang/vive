/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_XBM_H
#define VIVE_XBM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_xbm_read_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
bool vive_xbm_write_header(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_xbm_write_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t *, uint64_t *);
bool vive_xbm_write_end(uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_xbm_writable(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t *, uint64_t *);
bool vive_xbm_readable(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif

#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY) && defined(VIVE_XBM_DECODE)
static inline bool ff_xbm_dimensions(uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_xbm_get_frame(uint64_t, uint64_t *);
static inline bool ff_xbm_output(uint64_t, uint64_t, uint64_t);
static inline bool ff_xbm_decode_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
static inline bool ff_xbm_invalid_byte(uint64_t, uint64_t);
static inline bool ff_xbm_publish_frame(uint64_t);
static inline bool ff_xbm_discard_frame(uint64_t);
#endif
#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY) && defined(VIVE_XBM_ENCODE)
static inline bool ff_xbm_get_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_xbm_header(uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_xbm_encode_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                     uint64_t *, uint64_t *);
static inline bool ff_xbm_finish(uint64_t, uint64_t, uint64_t *);
static inline bool ff_xbm_publish_packet(uint64_t, uint64_t);
static inline bool ff_xbm_discard_packet(uint64_t);
#endif
