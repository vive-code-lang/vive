/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef AVCODEC_FOURXM_VIVE_H
#define AVCODEC_FOURXM_VIVE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_fourxm_predict(const uint8_t *src, size_t src_size,
                         uint8_t *dst, size_t dst_size,
                         uint64_t source, uint64_t target, uint64_t motion,
                         uint64_t logw, uint64_t rows, uint64_t stride,
                         uint64_t scale, uint64_t dc, uint64_t big);
bool vive_fourxm_classic_idct(uint8_t *blocks, size_t block_bytes, uint8_t *temp, size_t temp_bytes,
                              uint64_t gray, uint64_t big);
bool vive_fourxm_rgb_block(const uint8_t *blocks, size_t block_bytes, uint8_t *dst, size_t dst_bytes,
                           uint64_t stride, uint64_t tile_x, uint64_t tile_y, uint64_t big);
bool vive_fourxm_p_code(uint64_t version, uint64_t shape, uint64_t prefix, uint64_t *symbol, uint64_t *bits);
bool vive_fourxm_p_split(uint64_t tag, uint64_t logw, uint64_t logh, uint64_t stride,
                        uint64_t *child_w, uint64_t *child_h, uint64_t *table, uint64_t *second);
bool vive_fourxm_p_command(const uint8_t *codes, size_t code_size, const uint8_t *words, size_t word_size,
                          const uint8_t *table, size_t table_size, uint64_t version, uint64_t tag, uint64_t big,
                          uint64_t *used, uint64_t *word_used, uint64_t *motion, uint64_t *scale,
                          uint64_t *dc, uint64_t *action);
bool vive_fourxm_literal_pair(const uint8_t *words, size_t available,
                              uint8_t *frame, size_t extent, uint64_t target, uint64_t logw,
                              uint64_t stride, uint64_t big, uint64_t *consumed);
bool vive_fourxm_header(const uint8_t *src, size_t bytes, uint64_t declared,
                        uint64_t *kind, uint64_t *chunk, uint64_t *fits);
bool vive_fourxm_output_plane(uint64_t extent, uint64_t offset, uint64_t pitch,
                              uint64_t width, uint64_t rows, uint64_t base,
                              uint64_t packet, uint64_t readable,
                              uint64_t *low, uint64_t *step);
bool vive_fourxm_p_streams(const uint8_t *body, size_t length,
                          const uint8_t *old_sizes, size_t old_size_bytes,
                          uint64_t version, uint64_t *bit_start, uint64_t *bits,
                          uint64_t *words, uint64_t *bytes, uint64_t *word_start,
                          uint64_t *byte_start, uint64_t *fits);
bool vive_fourxm_motion_table(const uint8_t *pairs, size_t size,
                              uint8_t *offsets, size_t extent, uint64_t version,
                              uint64_t stride, uint64_t big);
bool vive_fourxm_fragment(const uint8_t *packet, size_t bytes,
                          const uint8_t *slots, size_t extent,
                          uint64_t count, uint64_t stride, uint64_t id_at, uint64_t size_at,
                          uint64_t big, uint64_t version, uint64_t ordinal, uint64_t padding,
                          uint64_t *id, uint64_t *slot, uint64_t *total,
                          uint64_t *stale0, uint64_t *stale1, uint64_t *action);
bool vive_fourxm_intra_frame(const uint8_t *src, size_t size, uint8_t *dst,
                            size_t extent, uint64_t width, uint64_t height,
                            uint64_t start, uint64_t big, uint64_t *next,
                            uint64_t *warnings, uint64_t *done);
#endif

#endif
