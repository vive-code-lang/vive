/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVF_PACKET_H
#define VIVE_AVF_PACKET_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_avf_acquire(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_avf_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_avf_copy_audio(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_avf_discard(uint64_t);
bool ff_avf_layout(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_avf_payload(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_avf_planes(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_avf_pop(uint64_t, uint64_t);
bool ff_avf_release(uint64_t);
bool ff_avf_scratch(uint64_t, uint64_t, uint64_t *);
bool ff_avf_timing(uint64_t, uint64_t, uint64_t);
bool ff_avf_video_copy(uint64_t, uint64_t, uint64_t *);
bool vive_avf_interleave(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_avf_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
#endif
