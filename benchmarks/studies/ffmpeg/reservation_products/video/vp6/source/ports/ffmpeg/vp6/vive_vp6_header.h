/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP6_HEADER_H
#define VIVE_VP6_HEADER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vp6_frame_tag(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_vp6_frame_header(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif

bool ff_vp6_mark(uint64_t ctx, uint64_t keymask, uint64_t quant);
bool ff_vp6_flavor(uint64_t ctx, uint64_t filter, uint64_t interlace, uint64_t table);
bool ff_vp6_shape(uint64_t ctx, uint64_t *macroblocks, uint64_t *coded_w,
                  uint64_t *coded_h, uint64_t *width, uint64_t *height, uint64_t *extra);
bool ff_vp6_invalid_size(uint64_t ctx, uint64_t w, uint64_t h);
bool ff_vp6_set_coded(uint64_t ctx, uint64_t w, uint64_t h);
bool ff_vp6_dimensions(uint64_t ctx, uint64_t w, uint64_t h, uint64_t *result);
bool ff_vp6_cropping(uint64_t ctx, uint64_t *crop, uint64_t *width, uint64_t *height);
bool ff_vp6_set_display(uint64_t ctx, uint64_t w, uint64_t h);
bool ff_vp6_prior(uint64_t ctx, uint64_t *version, uint64_t *filter, uint64_t *w, uint64_t *h);
bool ff_vp6_main_range(uint64_t ctx, uint64_t offset, uint64_t size, uint64_t *result);
bool ff_vp6_bits(uint64_t ctx, uint64_t count, uint64_t *value);
bool ff_vp6_key_state(uint64_t ctx, uint64_t version, uint64_t golden);
bool ff_vp6_golden(uint64_t ctx, uint64_t value);
bool ff_vp6_deblock(uint64_t ctx, uint64_t value);
bool ff_vp6_mode(uint64_t ctx, uint64_t value);
bool ff_vp6_limits(uint64_t ctx, uint64_t variance, uint64_t vector);
bool ff_vp6_selection(uint64_t ctx, uint64_t value);
bool ff_vp6_default_coeff(uint64_t ctx, uint64_t huffman);
bool ff_vp6_huffman_bits(uint64_t ctx, uint64_t offset, uint64_t size, uint64_t *result);
bool ff_vp6_coeff_range(uint64_t ctx, uint64_t offset, uint64_t size, uint64_t *result);
bool ff_vp6_select_range(uint64_t ctx, uint64_t secondary);
#endif
