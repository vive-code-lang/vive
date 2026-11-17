/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_VECTORS_H
#define VIVE_SWSCALE_VECTORS_H
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

bool vive_swv_allocation(uint64_t);
bool vive_swv_gaussian_size(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_swv_fill(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_swv_scale(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_swv_normalize(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_swv_gaussian(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_swv_overlay(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_swv_without_nan(const uint8_t *, size_t, uint64_t);
bool vive_swv_plot(const uint8_t *, size_t, uint64_t);
bool vive_swv_default(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool ff_vive_swv_int32(uint64_t, uint64_t *);
bool ff_vive_swv_plot_entry(uint64_t, uint64_t);
bool ff_vive_swv_new(uint64_t, uint64_t, uint64_t *);
bool ff_vive_swv_length(uint64_t, uint64_t *);
bool ff_vive_swv_blur(uint64_t, uint64_t *);
bool ff_vive_swv_install(uint64_t, uint64_t, uint64_t);
bool ff_vive_swv_release(uint64_t);
bool ff_vive_swv_scale_handle(uint64_t, uint64_t);
bool ff_vive_swv_place(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_swv_adopt(uint64_t, uint64_t);
bool ff_vive_swv_poison(uint64_t);
bool ff_vive_swv_normalize_handle(uint64_t);
bool ff_vive_swv_validate(uint64_t);
bool ff_vive_swv_display(uint64_t);
#endif
