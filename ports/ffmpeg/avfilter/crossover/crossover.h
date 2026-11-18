/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_CROSSOVER_H
#define VIVE_FFMPEG_CROSSOVER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_cx_init(uint64_t ctx, uint8_t *split_text, size_t split_text_size, uint8_t *gain_text,
                  size_t gain_text_size, uint8_t *frequencies, size_t frequencies_size, uint8_t *levels,
                  size_t levels_size, uint64_t big, uint64_t invalid, uint64_t *code);
bool vive_cx_formats(uint64_t job, uint64_t precision, uint64_t *code);
bool vive_cx_setup(uint64_t ctx, uint64_t splits, uint64_t order, uint64_t width, uint64_t rate,
                   uint64_t channels, uint64_t big, uint64_t oom, uint64_t *code);
bool vive_cx_activate(uint64_t ctx, uint64_t bands, uint64_t channels, uint64_t threads, uint64_t oom,
                      uint64_t waiting, uint64_t *code);
bool vive_cx_slice(uint64_t job, uint64_t channels, uint64_t index, uint64_t workers);
bool vive_cx_close(uint64_t ctx);
bool vive_cx_storage(uint64_t splits, uint64_t order, uint64_t width, uint64_t *coeff_bytes,
                     uint64_t *history_bytes);
bool vive_cx_coefficients(const uint8_t *splits, size_t splits_size, uint8_t *coeff, size_t coeff_size,
                          uint64_t rate, uint64_t order, uint64_t big);
bool vive_cx_channel(uint64_t job, uint64_t ch, const uint8_t *gains, size_t gains_size, uint64_t level,
                     uint64_t order, uint64_t big);
bool vive_cx_gain(uint64_t gain, uint64_t negate, uint64_t width, uint64_t *bits);
bool vive_cx_cascade(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size,
                     const uint8_t *coeff, size_t coeff_size, uint8_t *history, size_t history_size,
                     uint64_t stages, uint64_t width, uint64_t big);

bool vxc_ack(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vxc_allocate(uint64_t, uint64_t, uint64_t, uint64_t);
bool vxc_append_output(uint64_t, uint64_t, uint64_t *);
bool vxc_close(uint64_t);
bool vxc_downstream(uint64_t, uint64_t, uint64_t *);
bool vxc_drop_in(uint64_t);
bool vxc_drop_out(uint64_t, uint64_t);
bool vxc_filter_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vxc_finish(uint64_t, uint64_t, uint64_t, uint64_t);
bool vxc_formats(uint64_t, uint64_t, uint64_t *);
bool vxc_forward(uint64_t, uint64_t, uint64_t *);
bool vxc_gain_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vxc_issue(uint64_t, uint64_t, uint64_t, uint64_t);
bool vxc_number(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *);
bool vxc_option_error(uint64_t, uint64_t, uint64_t, uint64_t);
bool vxc_prepare(uint64_t, uint64_t, uint64_t, uint64_t);
bool vxc_process(uint64_t, uint64_t, uint64_t);
bool vxc_receive(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vxc_render(uint64_t, uint64_t);
bool vxc_request(uint64_t);
bool vxc_set_splits(uint64_t, uint64_t);
bool vxc_stop(uint64_t, uint64_t);
bool vxc_storage(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vxc_wanted(uint64_t, uint64_t, uint64_t *);
#endif
