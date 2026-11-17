/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_VP8_RASTER_H
#define VIVE_VP8_RASTER_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define VP8_READ(name) const uint8_t *name, size_t name##_size
#define VP8_WRITE(name) uint8_t *name, size_t name##_size

bool vive_vp8_frame_header(VP8_READ(src), uint64_t *key, uint64_t *profile, uint64_t *show,
                           uint64_t *width, uint64_t *height, uint64_t *control, uint64_t *size);
bool vive_vp8_packet_policy(VP8_READ(src), VP8_WRITE(config), VP8_WRITE(parts), uint64_t logical, uint64_t key,
                            uint64_t start, uint64_t size, uint64_t discard, uint64_t padded, uint64_t *skip,
                            uint64_t *referenced, uint64_t *color, uint64_t *state, uint64_t *tokens);
bool vive_vp8_prepared_key_raster(VP8_READ(src), VP8_READ(config), VP8_WRITE(modes),
                                 VP8_WRITE(context), VP8_WRITE(coeff), VP8_WRITE(edge),
                                 VP8_READ(parts), VP8_WRITE(states), VP8_WRITE(y), VP8_WRITE(u),
                                 VP8_WRITE(v), uint64_t cols, uint64_t rows, uint64_t start,
                                 uint64_t size, uint64_t state, uint64_t tokens, uint64_t discard,
                                 uint64_t registered, uint64_t *complete);
typedef bool VP8InterRaster(VP8_READ(src), VP8_READ(config), VP8_READ(prior_modes), VP8_WRITE(modes),
                            VP8_READ(last), VP8_READ(gold), VP8_READ(alt), VP8_WRITE(context),
                            VP8_WRITE(coeff), VP8_WRITE(edge), VP8_WRITE(motion), VP8_WRITE(vectors),
                            VP8_READ(parts), VP8_WRITE(states), VP8_WRITE(y), VP8_WRITE(u), VP8_WRITE(v),
                            uint64_t cols, uint64_t rows, uint64_t start, uint64_t size, uint64_t state,
                            uint64_t count, uint64_t version, uint64_t discard, uint64_t *written);
VP8InterRaster vive_vp8_inter_raster;
VP8InterRaster vive_vp8_padded_inter_raster;

bool vive_vp8_key_entropy(VP8_WRITE(config), uint64_t *written);
bool vive_vp8_restore_entropy(VP8_WRITE(config), VP8_READ(saved), uint64_t *written);
bool vive_vp8_next_refs(VP8_READ(config), uint64_t refs, uint64_t slot, uint64_t key, uint64_t *next);
bool vive_vp8_crop(VP8_READ(src), VP8_WRITE(dst), uint64_t stride, uint64_t w, uint64_t h,
                   uint64_t *written);
bool vive_vp8_live_slots(uint64_t refs, uint64_t *used);
bool vive_vp8_free_slot(uint64_t refs, uint64_t *slot);
bool vive_vp8_picture_grid(uint64_t w, uint64_t h, uint64_t *cols, uint64_t *rows);
bool vive_vp8_picture_plane(VP8_WRITE(scratch), VP8_WRITE(dst), uint64_t first, uint64_t pitch,
                            uint64_t width, uint64_t height, uint64_t cols, uint64_t block,
                            uint64_t complete);
#undef VP8_READ
#undef VP8_WRITE
#endif
