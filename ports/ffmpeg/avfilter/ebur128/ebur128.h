/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_EBUR128_H
#define VIVE_FFMPEG_EBUR128_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ebu_coefficients(uint8_t *coeff, size_t coeff_size, uint64_t rate);
bool vive_ebu_init(uint64_t ctx, uint64_t video, uint64_t metadata, uint64_t peak, uint64_t swr,
                   uint64_t level, uint64_t quiet, uint64_t info, uint64_t verbose, uint64_t bad,
                   uint64_t oom, uint64_t *code);
bool vive_ebu_input(uint64_t ctx, uint64_t rate, uint64_t metadata, uint64_t peak);
bool vive_ebu_output(uint64_t ctx, uint64_t channels, uint64_t rate, uint64_t peak, uint64_t lfe,
                     uint64_t lfe2, uint64_t backmask, uint64_t oom, uint64_t *code);
bool vive_ebu_formats(uint64_t job, uint64_t video, uint64_t *code);
bool vive_ebu_finish(uint64_t ctx, uint64_t channels);
bool vive_ebu_pass(const uint8_t *src, size_t src_size, const uint8_t *coeff, size_t coeff_size,
                   uint8_t *state, size_t state_size, uint8_t *short_cache, size_t short_cache_size,
                   uint8_t *long_cache, size_t long_cache_size, uint8_t *sum_short, size_t sum_short_size,
                   uint8_t *sum_long, size_t sum_long_size, uint8_t *cursors, size_t cursors_size,
                   uint64_t channels, uint64_t avx, uint64_t big);
bool vive_ebu_peak(const uint8_t *samples, size_t samples_size, uint8_t *peaks, size_t peaks_size,
                   uint64_t channels, uint64_t big, uint64_t reset, uint64_t *result);
bool vive_ebu_merge_peaks(const uint8_t *now, size_t now_size, uint8_t *history, size_t history_size,
                          uint64_t raw, uint64_t big, uint64_t *db);
bool vive_ebu_db(uint64_t raw, uint64_t *value);
bool vive_ebu_activate(uint64_t ctx, uint8_t *global, size_t global_size, uint64_t rate, uint64_t block,
                       uint64_t peak, uint64_t video, uint64_t oom, uint64_t *code);
bool vive_ebu_histograms(uint8_t *state, size_t state_size, uint8_t *hist400, size_t hist400_size,
                         uint8_t *hist3000, size_t hist3000_size);
bool vive_ebu_tick(uint8_t *state, size_t state_size, uint8_t *hist400, size_t hist400_size,
                   uint8_t *hist3000, size_t hist3000_size, const uint8_t *weights, size_t weights_size,
                   const uint8_t *sum400, size_t sum400_size, const uint8_t *sum3000, size_t sum3000_size,
                   uint64_t n400, uint64_t n3000, uint64_t filled400, uint64_t filled3000,
                   uint64_t dual_mono, uint64_t panlaw, uint64_t big);
bool vive_ebu_report_tick(uint64_t ctx, uint64_t frame, uint64_t pts, const uint8_t *state,
                          size_t state_size, uint64_t metadata, uint64_t log_on, uint64_t flags,
                          uint64_t scale, uint64_t target, uint64_t channels);
bool vive_ebu_report_summary(uint64_t ctx, const uint8_t *state, size_t state_size, uint64_t dual,
                             uint64_t pan, uint64_t flags, uint64_t sample_peak, uint64_t true_peak);
bool vive_ebu_video_config(uint64_t link, uint64_t width, uint64_t height, uint64_t invalid, uint64_t *code);
bool vive_ebu_video_background(uint8_t *pic, size_t pic_size, uint8_t *rows, size_t rows_size,
                               const uint8_t *font, size_t font_size, uint64_t stride, uint64_t width,
                               uint64_t height, uint64_t meter);
bool vive_ebu_video_render(uint8_t *pic, size_t pic_size, const uint8_t *rows, size_t rows_size,
                           const uint8_t *font, size_t font_size, uint8_t *caption, size_t caption_size,
                           uint64_t stride, uint64_t width, uint64_t height, uint64_t meter, uint64_t target,
                           uint64_t gauge, uint64_t relative, uint64_t momentary, uint64_t short_term,
                           uint64_t integrated, uint64_t range);

bool vebu_allocate_picture(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vebu_bad_size(uint64_t, uint64_t, uint64_t);
bool vebu_format_caption(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool veu_acknowledge(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool veu_add_pad(uint64_t, uint64_t, uint64_t, uint64_t *);
bool veu_allocate_planes(uint64_t, uint64_t, uint64_t, uint64_t);
bool veu_audio_formats(uint64_t, uint64_t, uint64_t *);
bool veu_backward(uint64_t, uint64_t, uint64_t *);
bool veu_channel_id(uint64_t, uint64_t, uint64_t *);
bool veu_coefficients(uint64_t, uint64_t);
bool veu_configure_resampler(uint64_t, uint64_t, uint64_t *);
bool veu_consume(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool veu_create_histograms(uint64_t);
bool veu_current(uint64_t, uint64_t *);
bool veu_discard(uint64_t);
bool veu_dispose(uint64_t);
bool veu_forget(uint64_t);
bool veu_frame_samples(uint64_t, uint64_t *);
bool veu_log_decimal(uint64_t, uint64_t);
bool veu_log_level(uint64_t, uint64_t);
bool veu_log_line(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool veu_log_scale(uint64_t);
bool veu_log_summary(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool veu_newline(uint64_t);
bool veu_no_resampler(uint64_t);
bool veu_paint(uint64_t);
bool veu_peak_heading(uint64_t, uint64_t);
bool veu_peak_unit(uint64_t);
bool veu_peak_value(uint64_t, uint64_t, uint64_t, uint64_t *);
bool veu_pixel_format(uint64_t, uint64_t, uint64_t *);
bool veu_print_tick(uint64_t, uint64_t, uint64_t);
bool veu_ready(uint64_t, uint64_t);
bool veu_request(uint64_t);
bool veu_resample(uint64_t, uint64_t, uint64_t *);
bool veu_sample_peak_storage(uint64_t, uint64_t);
bool veu_sample_peaks(uint64_t, uint64_t, uint64_t);
bool veu_samples(uint64_t, uint64_t, uint64_t, uint64_t);
bool veu_select_block(uint64_t, uint64_t);
bool veu_send_status(uint64_t, uint64_t, uint64_t, uint64_t);
bool veu_set_meta(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool veu_set_weight(uint64_t, uint64_t, uint64_t);
bool veu_stop(uint64_t, uint64_t);
bool veu_submit(uint64_t, uint64_t, uint64_t, uint64_t *);
bool veu_summary(uint64_t);
bool veu_summary_newline(uint64_t);
bool veu_summary_peak(uint64_t, uint64_t, uint64_t);
bool veu_tick(uint64_t);
bool veu_timestamp(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool veu_true_peak_storage(uint64_t, uint64_t, uint64_t);
bool veu_true_peaks(uint64_t, uint64_t);
bool veu_video_frame(uint64_t, uint64_t, uint64_t *);
bool veu_wanted(uint64_t, uint64_t, uint64_t *);
bool veu_writable(uint64_t, uint64_t *);
#endif
