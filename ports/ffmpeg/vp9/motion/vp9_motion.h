/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_MOTION_H
#define VIVE_VP9_MOTION_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_vp9_motion_predict(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_vp9_motion_adjust(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_mv_pair(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vp9_mv_sub(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_mv_edge(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_mv_await(uint64_t, uint64_t);
#endif
