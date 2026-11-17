/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TAK_DECODE_EXPORTS_H
#define VIVE_TAK_DECODE_EXPORTS_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_tak_decoder_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_tak_decoder_receive(uint64_t x0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t *result);
bool vive_tak_decoder_close(uint64_t x0);
bool vive_tak_update_info(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1);
bool vive_tak_channel(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t *result0, uint64_t *result1, uint64_t *result2);
bool vive_tak_stereo(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6);
bool vive_tak_pair(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t *result);
bool vive_tak_raw(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
bool vive_tak_finish_plane(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3);
bool vive_tak_narrow(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4);
bool vive_tak_wide(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2);

bool ff_vive_tak_channel(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_tak_close(uint64_t);
bool ff_vive_tak_crc(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_tak_depth(uint64_t, uint64_t, uint64_t);
bool ff_vive_tak_finish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_tak_frame(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tak_header(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_tak_layout(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_tak_message(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_tak_output(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_tak_pair(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_tak_publish(uint64_t);
bool ff_vive_tak_raw(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_tak_scratch(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
