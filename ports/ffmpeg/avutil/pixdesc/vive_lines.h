/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_PIXDESC_LINES_H
#define VIVE_AVUTIL_PIXDESC_LINES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_pd_line_plan(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_pd_line_read(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                       const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_pd_line_write(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                        uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
