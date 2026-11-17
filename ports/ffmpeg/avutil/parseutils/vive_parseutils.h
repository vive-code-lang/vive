/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_PARSEUTILS_H
#define VIVE_AVUTIL_PARSEUTILS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_pu_video_size(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
bool vive_pu_video_rate(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_pu_ratio(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_pu_color_index(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_pu_color(const uint8_t *, size_t, uint64_t, const uint8_t *, size_t, uint64_t, uint64_t,
                   uint64_t *, uint64_t *, uint64_t *);
bool vive_pu_find_tag(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                      const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vpu_long(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vpu_expression(uint64_t, uint64_t *, uint64_t *);
bool ff_vpu_rational(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vpu_color_number(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vpu_alpha_byte(uint64_t, uint64_t *);
bool ff_vpu_random_color(uint64_t *);
bool ff_vpu_color_error(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vpu_tail_octet(uint64_t, uint64_t, uint64_t *);
#endif
