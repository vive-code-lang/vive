/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DECLICK_H
#define VIVE_FFMPEG_DECLICK_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_dc_geometry(uint8_t *state, size_t state_bytes, uint64_t rate, uint64_t millis, uint64_t overlap,
                      uint64_t ar, uint64_t burst, uint64_t method, uint64_t *size, uint64_t *order,
                      uint64_t *burst_samples, uint64_t *hop, uint64_t *skip, uint64_t *tx_size,
                      uint64_t *inverse_scale);
bool vive_dc_window(uint64_t tx, uint8_t *x, size_t x_bytes, uint8_t *y, size_t y_bytes, uint8_t *a,
                    size_t a_bytes, uint8_t *b, size_t b_bytes, uint8_t *taper, size_t taper_bytes,
                    uint64_t size, uint64_t hop, uint64_t tx_size, uint64_t big);
bool vive_dc_predict(const uint8_t *src, size_t src_bytes, uint8_t *coefficients, size_t coefficients_bytes,
                     uint8_t *correlation, size_t correlation_bytes, uint8_t *tmp, size_t tmp_bytes,
                     uint64_t order, uint64_t size, uint64_t big, uint64_t *sigma, uint64_t *finite);
bool vive_dc_factor(const uint8_t *src, size_t src_bytes, const uint8_t *coefficients,
                    size_t coefficients_bytes, const uint8_t *indices, size_t indices_bytes, uint8_t *aux,
                    size_t aux_bytes, uint8_t *matrix, size_t matrix_bytes, uint8_t *vector,
                    size_t vector_bytes, uint64_t order, uint64_t n, uint64_t big, uint64_t *status);
bool vive_dc_substitute(const uint8_t *matrix, size_t matrix_bytes, const uint8_t *vector,
                        size_t vector_bytes, uint8_t *y, size_t y_bytes, uint8_t *result, size_t result_bytes,
                        uint64_t n);
bool vive_dc_clips(const uint8_t *src, size_t src_bytes, uint8_t *dst, size_t dst_bytes, uint8_t *flags,
                   size_t flags_bytes, uint8_t *indices, size_t indices_bytes, uint8_t *hist,
                   size_t hist_bytes, uint64_t order, uint64_t size, uint64_t bins, uint64_t threshold,
                   uint64_t big, uint64_t *count);
bool vive_dc_clicks(const uint8_t *src, size_t src_bytes, const uint8_t *coefficients,
                    size_t coefficients_bytes, uint8_t *dst, size_t dst_bytes, uint8_t *flags,
                    size_t flags_bytes, uint8_t *indices, size_t indices_bytes, uint64_t order, uint64_t size,
                    uint64_t sigma, uint64_t threshold, uint64_t burst, uint64_t big, uint64_t *count);
bool vive_dc_apply(const uint8_t *indices, size_t indices_bytes, const uint8_t *values, size_t values_bytes,
                   const uint8_t *enabled, size_t enabled_bytes, uint8_t *dst, size_t dst_bytes,
                   uint8_t *marks, size_t marks_bytes, uint64_t n, uint64_t big);
bool vive_dc_overlap(const uint8_t *repaired, size_t repaired_bytes, const uint8_t *taper, size_t taper_bytes,
                     uint8_t *buffer, size_t buffer_bytes, uint8_t *marks, size_t marks_bytes, uint8_t *out,
                     size_t out_bytes, uint64_t size, uint64_t hop, uint64_t skip, uint64_t save,
                     uint64_t big);
bool vive_dc_repairs(const uint8_t *marks, size_t marks_bytes, uint64_t hop, uint64_t big, uint64_t *count);
bool vive_dc_enabled(uint8_t *plane, size_t plane_bytes, uint64_t count, uint64_t active, uint64_t big);
bool vive_dc_prepare(uint64_t job, uint64_t clip, uint64_t oom, uint64_t *status);
bool vive_dc_finish(uint64_t job, uint64_t n);
bool vive_dc_activate(uint64_t context, uint8_t *state, size_t state_bytes, uint64_t size, uint64_t hop,
                      uint64_t skip, uint64_t channels, uint64_t rate, uint64_t num, uint64_t den,
                      uint64_t eof_code, uint64_t not_ready, uint64_t oom, uint64_t *status);
bool vive_dc_summary(uint64_t context, const uint8_t *state, size_t state_bytes, uint64_t clips);

bool vdeclick_fft(uint64_t job, uint64_t pass);
bool vdeclick_summary(uint64_t ctx, uint64_t clips, uint64_t errors, uint64_t samples, uint64_t percent);
bool vdeclick_predict(uint64_t job, uint64_t *sigma, uint64_t *valid);
bool vdeclick_copy(uint64_t job);
bool vdeclick_clicks(uint64_t job, uint64_t sigma, uint64_t *count);
bool vdeclick_clips(uint64_t job, uint64_t *count);
bool vdeclick_reserve(uint64_t job, uint64_t which, uint64_t n);
bool vdeclick_factor(uint64_t job, uint64_t errors, uint64_t *status);
bool vdeclick_substitute(uint64_t job, uint64_t n);
bool vdeclick_mark_pending(uint64_t job, uint64_t n);
bool vdeclick_apply(uint64_t job, uint64_t errors);
bool vdeclick_overlap(uint64_t job);
bool vdeclick_output_status(uint64_t ctx, uint64_t *status);
bool vdeclick_stop_input(uint64_t ctx, uint64_t status);
bool vdeclick_consume(uint64_t ctx, uint64_t count, uint64_t *raw, uint64_t *samples,
                      uint64_t *pts, uint64_t *active, uint64_t *code);
bool vdeclick_write_input(uint64_t ctx, uint64_t raw, uint64_t samples, uint64_t *status);
bool vdeclick_write_enabled(uint64_t ctx, uint64_t samples, uint64_t enabled);
bool vdeclick_free(uint64_t raw);
bool vdeclick_queued(uint64_t ctx, uint64_t *count);
bool vdeclick_new_frame(uint64_t ctx, uint64_t count, uint64_t *raw);
bool vdeclick_peek(uint64_t ctx, uint64_t length, uint64_t enabled, uint64_t *status);
bool vdeclick_dispatch(uint64_t ctx, uint64_t output, uint64_t phase, uint64_t *code);
bool vdeclick_pending(uint64_t ctx, uint64_t ch, uint64_t *count);
bool vdeclick_repaired(uint64_t ctx, uint64_t ch, uint64_t hop, uint64_t *count);
bool vdeclick_drain(uint64_t ctx, uint64_t enabled, uint64_t n);
bool vdeclick_submit(uint64_t ctx, uint64_t raw, uint64_t samples, uint64_t pts, uint64_t *status);
bool vdeclick_ack(uint64_t ctx, uint64_t *yes, uint64_t *code);
bool vdeclick_end_output(uint64_t ctx, uint64_t code, uint64_t pts);
bool vdeclick_ready(uint64_t ctx);
bool vdeclick_wanted(uint64_t ctx, uint64_t *yes);
bool vdeclick_request(uint64_t ctx);

#endif
