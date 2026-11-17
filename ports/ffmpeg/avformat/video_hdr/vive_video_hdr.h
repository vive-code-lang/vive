/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_VIDEO_HDR_H
#define VIVE_FFMPEG_VIDEO_HDR_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool ff_vive_vhdr_mov_owned(uint64_t job, uint64_t group, uint64_t *raw);
bool ff_vive_vhdr_mov_alloc(uint64_t job, uint64_t group, uint64_t *raw);
bool ff_vive_vhdr_mov_read(uint64_t job, uint64_t width, uint64_t *value);
bool ff_vive_vhdr_mov_skip(uint64_t job, uint64_t n);
bool ff_vive_vhdr_mov_log(uint64_t job, uint64_t op, uint64_t event, uint64_t version);
bool ff_vive_vhdr_mov_setq(uint64_t raw, uint64_t group, uint64_t field, uint64_t numerator, uint64_t denominator);
bool ff_vive_vhdr_mov_set_light(uint64_t raw, uint64_t cll, uint64_t fall);
bool ff_vive_vhdr_mov_master_flags(uint64_t raw);
bool ff_vive_vhdr_mov_packet(uint64_t job, uint64_t group, uint64_t *raw);
bool ff_vive_vhdr_mov_flags(uint64_t raw, uint64_t *primaries, uint64_t *luminance);
bool ff_vive_vhdr_mov_light(uint64_t raw, uint64_t *cll, uint64_t *fall);
bool ff_vive_vhdr_mov_getq(uint64_t raw, uint64_t group, uint64_t field, uint64_t *num, uint64_t *den);
bool ff_vive_vhdr_mov_scale(uint64_t numerator, uint64_t denominator, uint64_t unit, uint64_t *value);
bool ff_vive_vhdr_mov_write(uint64_t job, uint64_t width, uint64_t word);
bool vive_mov_hdr_read(uint64_t job, uint64_t op, uint64_t size, uint64_t stream, uint64_t nomem, uint64_t *status);
bool vive_mov_hdr_write(uint64_t job, uint64_t group, uint64_t *size);

bool ff_vive_vhdr_mkv_coord(uint64_t job, uint64_t id, uint64_t *bits);
bool ff_vive_vhdr_mkv_set_color(uint64_t job, uint64_t id, uint64_t value);
bool ff_vive_vhdr_mkv_set_location(uint64_t job, uint64_t x, uint64_t y);
bool ff_vive_vhdr_mkv_alloc(uint64_t group, uint64_t *raw, uint64_t *size);
bool ff_vive_vhdr_mkv_attach(uint64_t job, uint64_t group, uint64_t raw, uint64_t size);
bool ff_vive_vhdr_mkv_release(uint64_t raw);
bool ff_vive_vhdr_mkv_set_light(uint64_t raw, uint64_t cll, uint64_t fall);
bool ff_vive_vhdr_mkv_setq(uint64_t raw, uint64_t i, uint64_t bits);
bool ff_vive_vhdr_mkv_master_flags(uint64_t raw, uint64_t primaries, uint64_t luminance);
bool vive_mkv_hdr_read(uint64_t job, uint64_t space, uint64_t primaries, uint64_t transfer, uint64_t range,
                       uint64_t horizontal, uint64_t vertical, uint64_t cll, uint64_t fall, uint64_t has_min,
                       uint64_t nomem, uint64_t *status);
bool ff_vive_vhdr_mkv_uint(uint64_t job, uint64_t id, uint64_t word);
bool ff_vive_vhdr_mkv_float(uint64_t job, uint64_t id, uint64_t bits);
bool ff_vive_vhdr_mkv_element(uint64_t job, uint64_t open);
bool ff_vive_vhdr_mkv_location(uint64_t loc, uint64_t *x, uint64_t *y);
bool ff_vive_vhdr_mkv_packet(uint64_t job, uint64_t group, uint64_t *raw);
bool ff_vive_vhdr_mkv_flags(uint64_t raw, uint64_t *primaries, uint64_t *luminance);
bool ff_vive_vhdr_mkv_light(uint64_t raw, uint64_t *cll, uint64_t *fall);
bool ff_vive_vhdr_mkv_getq(uint64_t raw, uint64_t id, uint64_t *num, uint64_t *den);
bool vive_mkv_hdr_write(uint64_t job, uint64_t transfer, uint64_t space, uint64_t primary, uint64_t range,
                        uint64_t loc, uint64_t trc_count, uint64_t space_count, uint64_t primary_count,
                        uint64_t range_count, uint64_t last_location);

#endif
