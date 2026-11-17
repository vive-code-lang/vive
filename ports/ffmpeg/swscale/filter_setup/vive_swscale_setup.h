/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_SETUP_H
#define VIVE_SWSCALE_SETUP_H
#include <stdbool.h>
#include <stdint.h>

bool vive_swz_layout(uint64_t vertical,uint64_t capabilities,uint64_t *align,uint64_t *unit);
bool vive_swz_pair(uint64_t request,uint64_t vertical,uint64_t flags,uint64_t align,uint64_t unit,
                   uint64_t cascade,uint64_t nomem,uint64_t *status);
bool vive_swz_workspace(uint64_t request,uint64_t width,uint64_t stride,uint64_t depth,uint64_t alpha,
                        uint64_t planes,uint64_t nomem,uint64_t *status);
bool ff_vive_swz_construct(uint64_t request,uint64_t vertical,uint64_t chroma,uint64_t flags,
                           uint64_t align,uint64_t unit,uint64_t *status);
bool ff_vive_swz_arrange(uint64_t request,uint64_t chroma,uint64_t *status);
bool ff_vive_swz_dither(uint64_t request,uint64_t index,uint64_t words,uint64_t *ready);
bool ff_vive_swz_offsets(uint64_t request,uint64_t alpha,uint64_t offset,uint64_t double_offset);
#endif
