/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DST_EXPORTS_H
#define VIVE_DST_EXPORTS_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

bool vive_dst_count(uint64_t rate, uint64_t *samples);
bool vive_dst_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_dst_receive(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
bool vive_dst_payload(uint64_t x0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint8_t *p5, size_t n5, uint8_t *p6, size_t n6, uint8_t *p7, size_t n7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t *result);

bool ff_vive_dst_note(uint64_t, uint64_t);
bool ff_vive_dst_format(uint64_t);
bool ff_vive_dst_prime(uint64_t, uint64_t);
bool ff_vive_dst_init(uint64_t);
bool ff_vive_dst_buffer(uint64_t, uint64_t, uint64_t *);
bool ff_vive_dst_unpack(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_dst_translate(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_dst_publish(uint64_t);
#endif
