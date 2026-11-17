/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SHORTEN_EXPORTS_H
#define VIVE_SHORTEN_EXPORTS_H
#include <stddef.h>
#include <stdbool.h>
#include <stdint.h>
bool vive_shn_append(uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t *result0, uint64_t *result1, uint64_t *result2);
bool vive_shn_channel(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t *result0, uint64_t *result1, uint64_t *result2);
bool vive_shn_close(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_shn_command(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3, uint64_t *result4, uint64_t *result5, uint64_t *result6);
bool vive_shn_header(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result0, uint64_t *result1);
bool vive_shn_init_history(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4);
bool vive_shn_plane(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6);
bool vive_shn_receive(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t *result);
bool ff_vive_shn_alloc_history(uint64_t, uint64_t, uint64_t *);
bool ff_vive_shn_alloc_lpc(uint64_t, uint64_t *);
bool ff_vive_shn_alloc_means(uint64_t, uint64_t, uint64_t *);
bool ff_vive_shn_append(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_shn_audio(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_shn_channel_free(uint64_t, uint64_t);
bool ff_vive_shn_consume(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_shn_control(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_shn_drop_frame(uint64_t);
bool ff_vive_shn_frame(uint64_t, uint64_t *);
bool ff_vive_shn_got(uint64_t, uint64_t);
bool ff_vive_shn_grow(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_shn_header(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_shn_init_channel(uint64_t, uint64_t);
bool ff_vive_shn_layout(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_shn_lpc_free(uint64_t);
bool ff_vive_shn_plane(uint64_t, uint64_t);
bool ff_vive_shn_ready(uint64_t, uint64_t);
bool ff_vive_shn_stream_free(uint64_t);
bool ff_vive_shn_unknown_type(uint64_t);
#endif
