/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ALAC_EXPORTS_H
#define VIVE_ALAC_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_alac_acquire(uint64_t, uint64_t, uint64_t *);
bool ff_vive_alac_alloc_error(uint64_t);
bool ff_vive_alac_allocate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_alac_channel(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_alac_description(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_alac_direct(uint64_t, uint64_t);
bool ff_vive_alac_finish(uint64_t);
bool ff_vive_alac_free(uint64_t, uint64_t, uint64_t);
bool ff_vive_alac_incomplete(uint64_t);
bool ff_vive_alac_missing_end(uint64_t);
bool ff_vive_alac_prefix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_alac_publish(uint64_t);
bool ff_vive_alac_remaining(uint64_t, uint64_t);
bool ff_vive_alac_scale(uint64_t, uint64_t);
bool ff_vive_alac_setup(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_alac_tag(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_alac_unpack_pcm(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_alac_unpack_extra(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_alac_channel(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3, uint64_t *result4);
bool vive_alac_close(uint64_t x0, uint64_t x1, uint64_t x2);
bool vive_alac_cookie(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result0, uint64_t *result1, uint64_t *result2);
bool vive_alac_describe(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t *result0, uint64_t *result1);
bool vive_alac_element(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3, uint64_t *result4, uint64_t *result5);
bool vive_alac_init(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_alac_post(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, const uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9);
bool vive_alac_prefix(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3, uint64_t *result4, uint64_t *result5, uint64_t *result6, uint64_t *result7);
bool vive_alac_receive(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
bool vive_alac_scale(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4);
bool vive_alac_unpack(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t *result0, uint64_t *result1);
#endif
