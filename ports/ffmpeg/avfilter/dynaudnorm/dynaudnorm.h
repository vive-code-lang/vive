/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DYNAUDNORM_H
#define VIVE_FFMPEG_DYNAUDNORM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_dyna_init(uint64_t ctx, uint64_t size);
bool vive_dyna_init_channels(uint8_t *histories, size_t histories_size, uint64_t channels);
bool vive_dyna_config(uint64_t ctx, uint8_t *global, size_t global_size, uint8_t *weights,
                      size_t weights_size, uint8_t *enabled, size_t enabled_size, uint64_t rate,
                      uint64_t channels, uint64_t millis, uint64_t size, uint64_t overlap, uint64_t has_expr,
                      uint64_t oom, uint64_t *code);
bool vive_dyna_command(uint64_t job, uint64_t ctx, uint8_t *global, size_t global_size, uint8_t *weights,
                       size_t weights_size, uint8_t *histories, size_t histories_size, uint64_t rate,
                       uint64_t channels, uint64_t old_size, uint64_t oom, uint64_t *code);
bool vive_dyna_activate(uint64_t ctx, uint8_t *global, size_t global_size, const uint8_t *weights,
                        size_t weights_size, uint8_t *channel_data, size_t channel_data_size,
                        uint8_t *markers, size_t markers_size, const uint8_t *opts, size_t opts_size,
                        const uint8_t *selection, size_t selection_size, uint64_t channels, uint64_t rate,
                        uint64_t num, uint64_t den, uint64_t threads, uint64_t eof, uint64_t oom,
                        uint64_t waiting, uint64_t *code);
bool vive_dyna_uninit(uint64_t ctx);
bool vive_dyna_window(const uint8_t *src, size_t src_size, uint8_t *window, size_t window_size,
                      uint64_t length, uint64_t advance);
bool vive_dyna_analysis(uint64_t job, uint8_t *channel_data, size_t channel_data_size,
                        const uint8_t *weights, size_t weights_size, const uint8_t *options,
                        size_t options_size, uint64_t count, uint64_t channels, uint64_t length,
                        uint64_t advance, uint64_t sample_number, uint64_t rate, uint64_t threads);
bool vive_dyna_slice(uint64_t job, uint64_t mode, uint64_t channels, uint64_t index, uint64_t jobs);
bool vive_dyna_emit_one(uint64_t job, uint8_t *channel, size_t channel_size, uint64_t which,
                        uint64_t enabled);
bool vive_dyna_update_one(uint64_t job, uint8_t *channel, size_t channel_size, const uint8_t *weights,
                          size_t weights_size, const uint8_t *options, size_t options_size, uint64_t which,
                          uint64_t n, uint64_t channels, uint64_t sample_number, uint64_t rate);
bool vive_dyna_measure(const uint8_t *plane, size_t plane_size, uint64_t mask, uint64_t peak,
                       uint64_t energy, uint64_t big, uint64_t *peak_out, uint64_t *energy_out);
bool vive_dyna_dc(uint8_t *plane, size_t plane_size, uint64_t old, uint64_t first, uint64_t bypass,
                  uint64_t big, uint64_t *after);
bool vive_dyna_compress(uint8_t *plane, size_t plane_size, uint64_t previous, uint64_t next, uint64_t big);
bool vive_dyna_pad(uint8_t *plane, size_t plane_size, uint64_t alternate, uint64_t correct_dc, uint64_t bias,
                   uint64_t peak, uint64_t rms, uint64_t big);
bool vive_dyna_amplify(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size, uint64_t previous,
                       uint64_t next, uint64_t big);

bool vdyn_acknowledge(uint64_t, uint64_t *, uint64_t *);
bool vdyn_alloc_channels(uint64_t, uint64_t, uint64_t);
bool vdyn_alloc_window(uint64_t, uint64_t, uint64_t);
bool vdyn_allocate(uint64_t, uint64_t, uint64_t *);
bool vdyn_amplify(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdyn_amplify_channel(uint64_t, uint64_t);
bool vdyn_analyze_frame(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdyn_available(uint64_t, uint64_t, uint64_t *);
bool vdyn_backward(uint64_t, uint64_t *);
bool vdyn_bypass(uint64_t, uint64_t, uint64_t *);
bool vdyn_capacity(uint64_t, uint64_t *);
bool vdyn_command(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vdyn_compress(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdyn_consume(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vdyn_copy(uint64_t, uint64_t, uint64_t *);
bool vdyn_dc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vdyn_dispose(uint64_t);
bool vdyn_evaluate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vdyn_execute_emit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdyn_finish(uint64_t, uint64_t, uint64_t);
bool vdyn_frame_pts(uint64_t, uint64_t *);
bool vdyn_init_channels(uint64_t, uint64_t);
bool vdyn_layout_copy(uint64_t, uint64_t *);
bool vdyn_layout_parse(uint64_t);
bool vdyn_llrint(uint64_t, uint64_t *);
bool vdyn_log_length(uint64_t, uint64_t);
bool vdyn_measure(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vdyn_pad(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdyn_parallel_analysis(uint64_t, uint64_t);
bool vdyn_parse_expression(uint64_t, uint64_t *);
bool vdyn_pop(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vdyn_properties(uint64_t, uint64_t, uint64_t *);
bool vdyn_queue(uint64_t, uint64_t);
bool vdyn_queued(uint64_t, uint64_t *);
bool vdyn_ready(uint64_t, uint64_t);
bool vdyn_release(uint64_t);
bool vdyn_request(uint64_t);
bool vdyn_select_window(uint64_t, uint64_t, uint64_t *);
bool vdyn_set_size(uint64_t, uint64_t);
bool vdyn_size_warning(uint64_t, uint64_t);
bool vdyn_slide(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdyn_stop(uint64_t, uint64_t);
bool vdyn_submit(uint64_t, uint64_t, uint64_t *);
bool vdyn_update_channel(uint64_t, uint64_t);
bool vdyn_wanted(uint64_t, uint64_t *);
#endif
