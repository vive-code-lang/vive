/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RV34_VECTORS_H
#define VIVE_RV34_VECTORS_H
#include <stddef.h>
#include <stdbool.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_rv34_mv_syntax(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t kind, uint64_t big, uint64_t *fault);
bool vive_rv34_mv_fields(uint64_t ctx, const uint8_t *, size_t, uint8_t *, size_t, uint64_t kind,
                         uint64_t x, uint64_t y, uint64_t mbw, uint64_t stride, uint64_t third,
                         uint64_t pframe, uint64_t w1, uint64_t w2, uint64_t big);
#endif
bool ff_vive_rv34_mv_store(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_rv34_mv_render(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_rv34_mv_await(uint64_t, uint64_t);
bool ff_vive_rv34_mv_next(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_rv34_mv_load(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_rv34_mv_mask(uint64_t, uint64_t, uint64_t *);
#endif
