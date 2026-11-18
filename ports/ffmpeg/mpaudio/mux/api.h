/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_MUX_H
#define VIVE_MPA_MUX_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
bool vive_mpa_mux_gapless(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t *result0, uint64_t *result1);
bool vive_mpa_mux_header(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_mpa_mux_id3v1(uint64_t x0, uint8_t *p1, size_t n1, uint64_t *result);
bool vive_mpa_mux_init(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result0, uint64_t *result1, uint64_t *result2);
bool vive_mpa_mux_inspect(uint64_t writer, const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3);
bool vive_mpa_mux_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_mpa_mux_query(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_mpa_mux_trailer(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_mpa_mux_xing_add(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3, uint64_t *result4);
bool vive_mpa_mux_xing_finish(uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t x15, uint64_t *result0, uint64_t *result1);
bool vive_mpa_mux_xing_header(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, const uint8_t *p3, size_t n3, uint64_t x4);
bool vive_mpa_mux_xing_plan(uint64_t writer, uint64_t x0, uint64_t x1, uint64_t x2, uint8_t *p3, size_t n3, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3);

bool ff_vive_mpm_audio(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mpm_begin_id3(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mpm_end_id3(uint64_t);
bool ff_vive_mpm_end_xing(uint64_t);
bool ff_vive_mpm_genre(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mpm_has_xing(uint64_t, uint64_t *);
bool ff_vive_mpm_metadata(uint64_t, uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_mpm_mime(uint64_t, uint64_t *);
bool ff_vive_mpm_picture(uint64_t, uint64_t *);
bool ff_vive_mpm_pictures(uint64_t, uint64_t);
bool ff_vive_mpm_queue_pop(uint64_t, uint64_t *);
bool ff_vive_mpm_queue_put(uint64_t, uint64_t *);
bool ff_vive_mpm_queue_release(uint64_t);
bool ff_vive_mpm_report(uint64_t, uint64_t, uint64_t);
bool ff_vive_mpm_start_xing(uint64_t);
bool ff_vive_mpm_stream(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mpm_track(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mpm_write_tag(uint64_t);
bool ff_vive_mpm_crc(const uint8_t *, size_t, uint64_t, uint64_t *);
#endif
