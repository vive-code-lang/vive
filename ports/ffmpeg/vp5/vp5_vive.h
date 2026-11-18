/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP5_H
#define VIVE_VP5_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

bool ff_vp5_begin(uint64_t job, uint64_t *status);
bool ff_vp5_symbol(uint64_t coder, uint64_t probability, uint64_t *bit);
bool ff_vp5_range_end(uint64_t coder, uint64_t *ended);
bool ff_vp5_key(uint64_t context, uint64_t key);
bool ff_vp5_quantize(uint64_t context, uint64_t quant);
bool ff_vp5_interlaced(uint64_t context, uint64_t field);
bool ff_vp5_wrong_size(uint64_t context, uint64_t width, uint64_t height);
bool ff_vp5_resize(uint64_t context, uint64_t width, uint64_t height, uint64_t *status);
bool ff_vp5_exhausted(uint64_t context);
bool ff_vp5_above(uint64_t context, uint64_t block, uint64_t *dc);
bool ff_vp5_finish(uint64_t context, uint64_t block, uint64_t dc, uint64_t selector);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vp5_header(uint64_t job, uint64_t ctx, uint64_t coder, uint64_t has_blocks, uint64_t coded_w,
                     uint64_t coded_h, uint64_t invalid, uint64_t *out_status);
bool vive_vp5_vector(uint64_t coder, const uint8_t *sign, size_t sign_bytes, const uint8_t *dct,
                     size_t dct_bytes, const uint8_t *low, size_t low_bytes, const uint8_t *high,
                     size_t high_bytes, uint64_t *out_x, uint64_t *out_y);
bool vive_vp5_vector_model(uint64_t coder, uint8_t *sign, size_t sign_bytes, uint8_t *dct, size_t dct_bytes,
                           uint8_t *low, size_t low_bytes, uint8_t *high, size_t high_bytes);
bool vive_vp5_defaults(uint8_t *sign, size_t sign_bytes, uint8_t *dct, size_t dct_bytes, uint8_t *low,
                       size_t low_bytes, uint8_t *high, size_t high_bytes, uint8_t *stats, size_t stats_bytes,
                       const uint8_t *defaults, size_t defaults_bytes);
bool vive_vp5_coefficient_model(uint64_t coder, uint64_t key, uint8_t *dc, size_t dc_bytes, uint8_t *ac,
                                size_t ac_bytes, uint8_t *dc_context, size_t dc_context_bytes,
                                uint8_t *ac_context, size_t ac_context_bytes, uint8_t *defaults,
                                size_t defaults_bytes);
bool vive_vp5_coefficients(uint64_t ctx, uint64_t coder, const uint8_t *model, size_t model_bytes, uint64_t dccv,
                           uint64_t dcct, uint64_t ract, uint64_t acct, uint8_t *history, size_t history_bytes,
                           uint8_t *last, size_t last_bytes, const uint8_t *scan, size_t scan_bytes,
                           uint8_t *blocks, size_t blocks_bytes, uint64_t dequant, uint64_t big,
                           uint64_t invalid, uint64_t *out_status);
bool vive_vp5_edge(uint8_t *plane, size_t plane_bytes, uint64_t origin, uint64_t across, uint64_t along,
                   uint64_t threshold);
#endif
#endif
