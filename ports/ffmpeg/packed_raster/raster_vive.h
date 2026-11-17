/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PACKED_RASTER_H
#define VIVE_PACKED_RASTER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef bool RasterReader(const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *, uint64_t *, uint64_t *);
typedef bool RasterWriter(const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
extern RasterReader vive_raster_raw_rows, vive_raster_alias_rows;
extern RasterWriter vive_alias_pix_write, vive_wbmp_write;
bool vive_raster_writable(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_raster_readable(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif

#ifdef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
#ifdef VIVE_RASTER_DECODE
static inline bool ff_raster_format(uint64_t, uint64_t);
static inline bool ff_raster_dimensions(uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_raster_notice(uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_raster_acquire(uint64_t, uint64_t *);
static inline bool ff_raster_render(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
static inline bool ff_raster_publish(uint64_t, uint64_t);
static inline bool ff_raster_discard(uint64_t);
#endif
#ifdef VIVE_RASTER_ENCODE
static inline bool ff_raster_size_error(uint64_t, uint64_t, uint64_t);
static inline bool ff_raster_allocate(uint64_t, uint64_t, uint64_t *);
static inline bool ff_raster_write(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_raster_packet_publish(uint64_t, uint64_t);
static inline bool ff_raster_packet_discard(uint64_t);
#endif
#endif
