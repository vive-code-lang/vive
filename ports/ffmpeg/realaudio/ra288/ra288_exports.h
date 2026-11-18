/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RA288_EXPORTS_H
#define VIVE_RA288_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_dsp_dot_bits(const uint8_t *, size_t, const uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ra288_format(uint64_t job);
bool ff_vive_ra288_allocate(uint64_t job, uint64_t size, uint64_t *allocated);
bool ff_vive_ra288_note(uint64_t job, uint64_t event, uint64_t actual, uint64_t expected);
bool ff_vive_ra288_buffer(uint64_t job, uint64_t count, uint64_t *status);
bool ff_vive_ra288_render(uint64_t job, const uint8_t *src, size_t length);

bool vive_ra288_packet(const uint8_t *src, size_t size, uint8_t *state, size_t state_size,
                       uint8_t *out, size_t out_size, uint64_t big, uint64_t schedule,
                       uint64_t group, uint64_t invert);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ra288_open(uint64_t job, uint64_t align, uint64_t unsupported, uint64_t nomem,
                     uint64_t *status);
bool vive_ra288_receive(uint64_t job, const uint8_t *src, size_t size, uint64_t align,
                        uint64_t invalid, uint64_t external, uint64_t *status, uint64_t *published);
#endif
#endif
