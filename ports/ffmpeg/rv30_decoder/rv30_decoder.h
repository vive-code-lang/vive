/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RV30_DECODER_H
#define VIVE_RV30_DECODER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_rv30_slice(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *cursor, size_t,
                     uint64_t width, uint64_t height, uint64_t max_rpr, uint64_t *fault,
                     uint64_t *type, uint64_t *quant, uint64_t *pts, uint64_t *w, uint64_t *h,
                     uint64_t *start, uint64_t *rpr);
bool vive_rv30_intra(const uint8_t *, size_t, uint8_t *cursor, size_t, uint8_t *predictors, size_t,
                     uint64_t stride, uint64_t *fault);
bool vive_rv30_mb_type(const uint8_t *, size_t, uint8_t *cursor, size_t, uint64_t backward,
                       uint64_t *kind, uint64_t *warning);
bool vive_rv30_extra(const uint8_t *, size_t, uint64_t *max_rpr, uint64_t *required);
bool vive_rv30_filter_masks(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t width, uint64_t intra, uint64_t separate, uint64_t big);
bool vive_rv30_filter_plane(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            uint64_t origin, uint64_t stride, uint64_t count, uint64_t pitch,
                            uint64_t index, uint64_t component, uint64_t big);
#endif
#endif
