/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_LOUDNORM_H
#define VIVE_FFMPEG_LOUDNORM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_loudnorm_init(uint64_t ctx, uint8_t *state, size_t state_size, uint64_t target, uint64_t range,
                        uint64_t ceiling, uint64_t measured, uint64_t measured_lra, uint64_t measured_peak,
                        uint64_t threshold, uint64_t offset, uint64_t linear, uint64_t has_file,
                        uint64_t format, uint64_t invalid, uint64_t *code);
bool vive_loudnorm_config(uint64_t ctx, uint8_t *state, size_t state_size, uint8_t *gains, size_t gains_size,
                          uint8_t *peak_state, size_t peak_state_size, uint64_t channels, uint64_t rate,
                          uint64_t dual, uint64_t oom, uint64_t *code);
bool vive_loudnorm_activate(uint64_t ctx, uint8_t *state, size_t state_size, uint8_t *gains,
                            size_t gains_size, uint8_t *stamps, size_t stamps_size, uint64_t oom,
                            uint64_t waiting, uint64_t *code);
bool vive_loudnorm_formats(uint64_t job, const uint8_t *state, size_t state_size, uint64_t *code);
bool vive_loudnorm_uninit(uint64_t ctx, const uint8_t *state, size_t state_size, uint64_t ready,
                          uint64_t format);
bool vive_loudnorm_render(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size, uint8_t *state,
                          size_t state_size, uint8_t *gains, size_t gains_size, uint8_t *peak_state,
                          size_t peak_state_size, uint8_t *history, size_t history_size, uint8_t *look,
                          size_t look_size, uint8_t *previous, size_t previous_size, uint64_t count,
                          uint64_t channels, uint64_t big, uint64_t *frames);
bool vive_loudnorm_history_frame(uint8_t *state, size_t state_size, const uint8_t *history,
                                 size_t history_size, uint8_t *dst, size_t dst_size, uint64_t channels);

bool vln_acknowledge(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vln_allocate(uint64_t, uint64_t, uint64_t *);
bool vln_backwards(uint64_t, uint64_t *);
bool vln_bad_report(uint64_t);
bool vln_buffer(uint64_t, uint64_t, uint64_t);
bool vln_close_stats(uint64_t);
bool vln_consume(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vln_controls(uint64_t, uint64_t, uint64_t);
bool vln_dispose(uint64_t);
bool vln_dual(uint64_t, uint64_t);
bool vln_emit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vln_formats(uint64_t, uint64_t *);
bool vln_history(uint64_t, uint64_t);
bool vln_make_meter(uint64_t, uint64_t, uint64_t, uint64_t);
bool vln_measure(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vln_open_stats(uint64_t, uint64_t *);
bool vln_output_status(uint64_t, uint64_t, uint64_t);
bool vln_properties(uint64_t, uint64_t);
bool vln_rate(uint64_t, uint64_t *);
bool vln_record_audio(uint64_t, uint64_t, uint64_t, uint64_t);
bool vln_release(uint64_t);
bool vln_render(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vln_request(uint64_t);
bool vln_resize(uint64_t, uint64_t);
bool vln_sample_peak(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vln_stamp(uint64_t, uint64_t);
bool vln_stop_input(uint64_t, uint64_t);
bool vln_submit(uint64_t, uint64_t, uint64_t *);
bool vln_wanted(uint64_t, uint64_t *);
#endif
