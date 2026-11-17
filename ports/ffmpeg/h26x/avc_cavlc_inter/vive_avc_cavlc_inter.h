/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_CAVLC_INTER_H
#define VIVE_AVC_CAVLC_INTER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_cavlc_inter(const uint8_t *src, size_t size, uint64_t ctx, uint64_t start, uint64_t cap,
                          uint64_t partitions, uint64_t mode, uint64_t initial_allowed, uint64_t lists,
                          uint64_t l0, uint64_t l1, uint64_t mbaff, uint64_t b_slice, uint64_t direct8,
                          uint64_t *finish, uint64_t *final_mode, uint64_t *final_allowed);
bool vive_cavlc_ref_rectangle(uint8_t *dst, size_t size, uint64_t at, uint64_t width, uint64_t height,
                              uint64_t value, uint64_t first);
bool vive_cavlc_mv_rectangle(uint8_t *dst, size_t size, uint64_t at, uint64_t width, uint64_t height,
                             uint64_t x, uint64_t y, uint64_t big);
#endif

bool vaci_save_sub(uint64_t ctx, uint64_t part, uint64_t mode);
bool vaci_sub_types(uint64_t ctx, uint64_t *flags);
bool vaci_direct(uint64_t ctx, uint64_t input, uint64_t *updated);
bool vaci_invalid_sub(uint64_t ctx, uint64_t pos, uint64_t code, uint64_t is_b);
bool vaci_invalid_ref(uint64_t ctx, uint64_t pos, uint64_t code);
bool vaci_set_refs(uint64_t ctx, uint64_t list, uint64_t at,
                   uint64_t width, uint64_t height, uint64_t value);
bool vaci_ref_at(uint64_t ctx, uint64_t list, uint64_t at, uint64_t *reference);
bool vaci_set_vectors(uint64_t ctx, uint64_t list, uint64_t at, uint64_t width, uint64_t height,
                      uint64_t x, uint64_t y);
bool vaci_predict(uint64_t ctx, uint64_t list, uint64_t index, uint64_t width, uint64_t reference,
                  uint64_t kind, uint64_t *x, uint64_t *y);
#endif
