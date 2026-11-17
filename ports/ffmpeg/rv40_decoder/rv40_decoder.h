/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RV40_DECODER_H
#define VIVE_RV40_DECODER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_rv40_row_strength(uint64_t job, uint64_t at, uint64_t dir, uint64_t beta, uint64_t beta2,
                               uint64_t edge, uint64_t *p, uint64_t *q, uint64_t *strong);
bool ff_vive_rv40_row_strong(uint64_t job, uint64_t at, uint64_t dir, uint64_t alpha, uint64_t limit,
                             uint64_t dither, uint64_t chroma);
bool ff_vive_rv40_row_weak(uint64_t job, uint64_t at, uint64_t dir, uint64_t p, uint64_t q, uint64_t alpha,
                           uint64_t beta, uint64_t limit, uint64_t lq, uint64_t lp);
bool ff_vive_rv40_size_check(uint64_t job, uint64_t width, uint64_t height, uint64_t *status);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_rv40_filter_masks(const uint8_t *types, size_t type_len, uint8_t *luma, size_t luma_len,
                            uint8_t *motion, size_t motion_len, uint8_t *chroma, size_t chroma_len,
                            uint64_t count, uint64_t intra, uint64_t separate, uint64_t big);
bool vive_rv40_filter_plane(uint64_t job, const uint8_t *codes, size_t code_len, const uint8_t *motion,
                            size_t motion_len, const uint8_t *types, size_t type_len, const uint8_t *quant,
                            size_t quant_len, uint64_t row, uint64_t count, uint64_t height,
                            uint64_t pitch, uint64_t stride, uint64_t component, uint64_t pixels,
                            uint64_t hardmask, uint64_t big);
bool vive_rv40_intra(const uint8_t *data, size_t data_len, uint8_t *state, size_t state_len,
                     const uint8_t *cells, size_t cells_len, const uint8_t *bases, size_t bases_len,
                     uint8_t *modes, size_t modes_len, uint64_t stride, uint64_t first_line, uint64_t big);
bool vive_rv40_mb(const uint8_t *data, size_t data_len, uint8_t *state, size_t state_len,
                  const uint8_t *cells, size_t cells_len, const uint8_t *bases, size_t bases_len,
                  const uint8_t *types, size_t type_len, const uint8_t *available, size_t avail_len,
                  uint64_t mb, uint64_t stride, uint64_t count, uint64_t is_p, uint64_t skip, uint64_t big,
                  uint64_t *next_skip, uint64_t *kind, uint64_t *escape);
bool vive_rv40_slice(const uint8_t *data, size_t data_len, uint8_t *state, size_t state_len, uint64_t job,
                     uint64_t prev_w, uint64_t prev_h, uint64_t invalid, uint64_t *status, uint64_t *kind,
                     uint64_t *quant, uint64_t *vlc, uint64_t *pts, uint64_t *width, uint64_t *height,
                     uint64_t *start);
bool vive_rv40_tables(uint8_t *cells, size_t cells_len, uint8_t *bases, size_t bases_len, uint8_t *scratch,
                      size_t scratch_len, uint64_t big, uint64_t *used);
#endif
#endif
