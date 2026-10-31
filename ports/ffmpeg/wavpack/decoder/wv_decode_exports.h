/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WV_DECODE_EXPORTS_H
#define VIVE_WV_DECODE_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_wv_channel_info(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_wv_packet_view(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_wv_block_extent(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_wv_plane_extent(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_wv_dsd_copy(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t *result);
bool vive_wv_dsd_fast(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint8_t *p5, size_t n5, uint8_t *p6, size_t n6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t *result);
bool vive_wv_dsd_high(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t *result);
bool vive_wv_receive(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_wv_begin(uint64_t, uint64_t);
bool ff_vive_wv_modulation(uint64_t, uint64_t);
bool ff_vive_wv_block(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wv_state(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wv_await(uint64_t);
bool ff_vive_wv_translate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_wv_signal(uint64_t);
bool ff_vive_wv_diagnostic(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_wv_unref(uint64_t);
bool ff_vive_wv_got(uint64_t);
#endif
