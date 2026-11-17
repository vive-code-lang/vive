/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VIDEO_MASKS_H
#define VIVE_VIDEO_MASKS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_mask_pixel(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_mask_row(const uint8_t *,size_t,const uint8_t *,size_t,const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
bool vive_mask_config(uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_mask_frame(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_mask_slice(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);

bool ff_mask_dimensions(uint64_t ctx,uint64_t i,uint64_t *w,uint64_t *h);
bool ff_mask_size_error(uint64_t ctx,uint64_t i,uint64_t *ret);
bool ff_mask_start(uint64_t ctx,uint64_t count,uint64_t *ret);
bool ff_mask_input(uint64_t ctx,uint64_t i,uint64_t after);
bool ff_mask_configured(uint64_t ctx,uint64_t *ret);
bool ff_mask_fetch(uint64_t ctx,uint64_t i,uint64_t *ret);
bool ff_mask_output(uint64_t ctx,uint64_t clone,uint64_t *raw);
bool ff_mask_properties(uint64_t ctx);
bool ff_mask_dispatch(uint64_t ctx,uint64_t jobs,uint64_t *ret);
bool ff_mask_release(uint64_t raw);
bool ff_mask_publish(uint64_t ctx,uint64_t raw,uint64_t *ret);
bool ff_mask_row(uint64_t ctx,uint64_t p,uint64_t y,uint64_t active,uint64_t size,uint64_t unit,uint64_t maximum,uint64_t *valid);
#endif
