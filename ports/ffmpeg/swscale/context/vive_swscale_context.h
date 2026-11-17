/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_CONTEXT_H
#define VIVE_SWSCALE_CONTEXT_H
#include <stdbool.h>
#include <stdint.h>
#include "vive_swscale_single.h"
#include <stddef.h>

bool vive_swc_open(uint64_t previous, uint64_t request, const uint8_t *old, size_t nold,
                   const uint8_t *wanted, size_t nwanted, uint64_t big, uint64_t *handle);
bool vive_swc_init(uint64_t ctx, uint64_t filters, uint64_t enosys, uint64_t nomem,
                   uint64_t unknown, uint64_t *status);
bool vive_swc_matrix(const uint8_t *coeffs, size_t nc, const uint8_t *defaults, size_t ns,
                     uint8_t *dst, size_t nd, uint64_t big);
bool vive_swc_equal_table(const uint8_t *a, size_t na, const uint8_t *b, size_t nb, uint64_t *equal);
bool vive_swc_dispose(uint64_t ctx, uint64_t graphs, uint64_t dithers, uint64_t stages);
bool vive_swc_details(uint64_t ctx, uint64_t reply, uint64_t *status);
bool vive_swc_set_colors(uint64_t ctx, uint64_t request, uint64_t sr, uint64_t dr,
                         uint64_t bright, uint64_t contrast, uint64_t sat, uint64_t *status);

bool vive_swc_preflight(uint64_t ctx, uint64_t flags, uint64_t sw, uint64_t sh, uint64_t dw, uint64_t dh, uint64_t invalid, uint64_t *status);
bool vive_swc_construct(uint64_t request, uint64_t *handle);
bool ff_vive_swc_storage(uint64_t *out);
bool ff_vive_swc_option_defaults(uint64_t handle);
bool ff_vive_swc_initialize_warnings(uint64_t handle);
bool ff_vive_swc_release(uint64_t handle);
bool ff_vive_swc_option_copy(uint64_t target, uint64_t source);
bool ff_vive_swc_install(uint64_t handle, uint64_t request);
bool ff_vive_swc_initialize(uint64_t handle, uint64_t request, uint64_t *code);
bool ff_vive_swc_frames(uint64_t handle, uint64_t *ready);
bool ff_vive_swc_rgb_once(uint64_t *failed);
bool ff_vive_swc_jpeg_format(uint64_t handle, uint64_t side, uint64_t *changed);
bool ff_vive_swc_deprecated(uint64_t handle);
bool ff_vive_swc_threads(uint64_t handle, uint64_t *count);
bool ff_vive_swc_start_threads(uint64_t handle, uint64_t *code);
bool ff_vive_swc_set_threads(uint64_t handle, uint64_t count);
bool ff_vive_swc_slice_storage(uint64_t handle, uint64_t count, uint64_t *ready);
bool ff_vive_swc_new_slice(uint64_t handle, uint64_t i, uint64_t *address);
bool ff_vive_swc_copy_slice_options(uint64_t slice, uint64_t parent, uint64_t *code);
bool ff_vive_swc_init_single(uint64_t handle, uint64_t filters, uint64_t *code);
bool ff_vive_swc_serial_dither(uint64_t slice, uint64_t *yes);
bool ff_vive_swc_report_serial(uint64_t handle);
bool ff_vive_swc_initial_colors(uint64_t ctx, uint64_t *contrast, uint64_t *sat, uint64_t *depth);
bool ff_vive_swc_default_colors(uint64_t ctx);
bool ff_vive_swc_pixel_formats(uint64_t ctx, uint64_t *src, uint64_t *dst, uint64_t *zero);
bool ff_vive_swc_disable_blend(uint64_t ctx);
bool ff_vive_swc_endian(uint64_t fmt, uint64_t *supported, uint64_t *other);
bool ff_vive_swc_supports(uint64_t fmt, uint64_t output, uint64_t *supported);
bool ff_vive_swc_flags(uint64_t ctx, uint64_t value);
bool ff_vive_swc_report_invalid(uint64_t ctx, uint64_t reason, uint64_t value);
bool ff_vive_swc_slices(uint64_t ctx, uint64_t *count);
bool ff_vive_swc_child(uint64_t ctx, uint64_t i, uint64_t *out);
bool ff_vive_swc_prepare(uint64_t ctx, uint64_t *code);
bool ff_vive_swc_formats(uint64_t ctx, uint64_t *sf, uint64_t *df,
                         uint64_t *sy, uint64_t *dy, uint64_t *sa,
                         uint64_t *da, uint64_t *wide);
bool ff_vive_swc_state(uint64_t ctx, uint64_t *sr, uint64_t *dr, uint64_t *b,
                       uint64_t *contrast, uint64_t *sat);
bool ff_vive_swc_compare(uint64_t ctx, uint64_t request, uint64_t which, uint64_t *equal);
bool ff_vive_swc_publish(uint64_t ctx, uint64_t request, uint64_t sr, uint64_t dr,
                         uint64_t bright, uint64_t contrast, uint64_t sat);
bool ff_vive_swc_range_convert(uint64_t ctx);
bool ff_vive_swc_depths(uint64_t ctx);
bool ff_vive_swc_main_stage(uint64_t ctx, uint64_t *address);
bool ff_vive_swc_first_stage(uint64_t ctx, uint64_t *address);
bool ff_vive_swc_delegate(uint64_t ctx, uint64_t request, uint64_t sr, uint64_t dr,
                          uint64_t b, uint64_t c, uint64_t s, uint64_t *code);
bool ff_vive_swc_dimensions(uint64_t ctx, uint64_t *sw, uint64_t *sh,
                            uint64_t *dw, uint64_t *dh);
bool ff_vive_swc_rgb_format(uint64_t wide, uint64_t alpha, uint64_t *format);
bool ff_vive_swc_intermediate(uint64_t ctx, uint64_t width, uint64_t height,
                              uint64_t format, uint64_t *code);
bool ff_vive_swc_make_stage(uint64_t ctx, uint64_t index, uint64_t sw, uint64_t sh,
                            uint64_t sf, uint64_t dw, uint64_t dh, uint64_t df, uint64_t *address);
bool ff_vive_swc_stage_alpha(uint64_t ctx, uint64_t stage);
bool ff_vive_swc_stage_ranges(uint64_t ctx, uint64_t a, uint64_t b);
bool ff_vive_swc_init_stage(uint64_t stage, uint64_t *code);
bool ff_vive_swc_yuv_to_rgb(uint64_t ctx, uint64_t request, uint64_t sr,
                            uint64_t bright, uint64_t contrast, uint64_t sat);
bool ff_vive_swc_rgb_to_yuv(uint64_t ctx, uint64_t request, uint64_t dr);
bool ff_vive_swc_expose_tables(uint64_t ctx, uint64_t reply);
bool ff_vive_swc_read_range(uint64_t ctx, uint64_t side, uint64_t *yuv, uint64_t *stored);
bool ff_vive_swc_put_range(uint64_t reply, uint64_t side, uint64_t value);
bool ff_vive_swc_expose_adjustments(uint64_t ctx, uint64_t reply);
bool ff_vive_swc_drop_hw(uint64_t ctx);
bool ff_vive_swc_drop_graph(uint64_t ctx, uint64_t i);
bool ff_vive_swc_drop_scheduler(uint64_t ctx);
bool ff_vive_swc_drop_dither(uint64_t ctx, uint64_t i);
bool ff_vive_swc_drop_frames(uint64_t ctx);
bool ff_vive_swc_drop_coefficients(uint64_t ctx);
bool ff_vive_swc_drop_machine_code(uint64_t ctx);
bool ff_vive_swc_drop_color_buffers(uint64_t ctx);
bool ff_vive_swc_stage(uint64_t ctx, uint64_t i, uint64_t *child);
bool ff_vive_swc_drop_intermediates(uint64_t ctx);
bool ff_vive_swc_drop_gamma(uint64_t ctx);
bool ff_vive_swc_drop_filters(uint64_t ctx);
bool ff_vive_swc_free(uint64_t ctx);
#endif
