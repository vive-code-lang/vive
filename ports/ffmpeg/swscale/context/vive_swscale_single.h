/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_SINGLE_ABI_H
#define VIVE_SWSCALE_SINGLE_ABI_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vive_swsi_preflight(uint64_t handle, uint64_t flags, uint64_t sw, uint64_t sh, uint64_t dw, uint64_t dh, uint64_t *status);
bool ff_vive_swsi_formats(uint64_t handle, uint64_t rounder, uint64_t *same, uint64_t *src_float, uint64_t *src_grayf, uint64_t *dst_grayf, uint64_t *dst_gray8, uint64_t *src_alpha, uint64_t *dst_alpha, uint64_t *alpha_enabled);
bool ff_vive_swsi_chroma(uint64_t handle, uint64_t *flags, uint64_t *horizontal, uint64_t *vertical);
bool ff_vive_swsi_storage(uint64_t handle, uint64_t sw, uint64_t dw, uint64_t *status, uint64_t *stride, uint64_t *depth);
bool ff_vive_swsi_phase(uint64_t handle, uint64_t flags, uint64_t horizontal, uint64_t *status);
bool ff_vive_swsi_early(uint64_t handle, uint64_t unscaled, uint64_t *status);
bool ff_vive_swsi_float_table(uint64_t handle);
bool ff_vive_swsi_depth(uint64_t handle, uint64_t depth);
bool ff_vive_swsi_blend(uint64_t handle, uint64_t unscaled, uint64_t filtered, uint64_t *status);
bool ff_vive_swsi_direct(uint64_t handle, uint64_t unscaled, uint64_t filtered, uint64_t flags, uint64_t *status);
bool ff_vive_swsi_fast(uint64_t handle, uint64_t *inline_mmxext, uint64_t *can_use);
bool ff_vive_swsi_axis(uint64_t handle, uint64_t vertical, uint64_t flags, uint64_t *status);
bool ff_vive_swsi_arch_workspace(uint64_t handle, uint64_t *status);
bool ff_vive_swsi_workspace(uint64_t handle, uint64_t stride, uint64_t alpha, uint64_t *status);
bool ff_vive_swsi_after_axes(uint64_t handle, uint64_t dh);
bool ff_vive_swsi_fallback(uint64_t handle, uint64_t status, uint64_t *result);
bool ff_vive_swsi_log_options(uint64_t handle, uint64_t *count, uint64_t *dest, uint64_t *native_mmxext, uint64_t *native_mmx, uint64_t *native_altivec);
bool ff_vive_swsi_log_flag(uint64_t i, uint64_t *flag);
bool ff_vive_swsi_dither_formats(uint64_t *bgr555, uint64_t *bgr565, uint64_t *rgb444be, uint64_t *rgb444le, uint64_t *bgr444be, uint64_t *bgr444le);
bool ff_vive_swsi_log(uint64_t handle, uint64_t idx, uint64_t dither, uint64_t cpu, uint64_t sw, uint64_t sh, uint64_t dw, uint64_t dh);
bool ff_vive_swsi_callbacks(uint64_t handle);
bool ff_vive_swsi_filters(uint64_t handle, uint64_t *status);
bool vive_swc_single(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
