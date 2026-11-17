/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP3_COEFFICIENTS_H
#define VIVE_VP3_COEFFICIENTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vp3t_bits(uint64_t, uint64_t, uint64_t *);
bool ff_vp3t_left(uint64_t, uint64_t *);
bool ff_vp3t_vlc(uint64_t, uint64_t, uint64_t *);
bool ff_vp3t_problem(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vp3t_mark(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vp3t_coded(uint64_t, uint64_t, uint64_t, uint64_t *);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vp3_packet_picture(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_vp3_read_coefficients(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vp4_read_coefficients(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                                uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
#endif
