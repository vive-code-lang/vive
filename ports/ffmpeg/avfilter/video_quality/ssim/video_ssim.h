/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VIDEO_SSIM_H
#define VIVE_VIDEO_SSIM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_video_ssim_plane(const uint8_t *main, size_t main_len, const uint8_t *ref, size_t ref_len,
                           uint8_t *sums, size_t sums_len, uint64_t ma, uint64_t ra, uint64_t ms,
                           uint64_t rs, uint64_t width, uint64_t height, uint64_t maximum, uint64_t job,
                           uint64_t jobs, uint64_t pair, uint64_t four, uint64_t big, uint64_t *bits);
bool vive_video_ssim_init(uint64_t host, uint64_t file_kind, uint64_t *code);
bool vive_video_ssim_config(uint8_t *widths, size_t widths_len, uint8_t *heights, size_t heights_len,
                            uint8_t *weights, size_t weights_len, uint8_t *labels, size_t labels_len,
                            uint64_t host, uint64_t w, uint64_t h, uint64_t refw, uint64_t refh,
                            uint64_t shiftx, uint64_t shifty, uint64_t components, uint64_t rgb,
                            uint64_t depth, uint64_t threads, uint64_t oom, uint64_t invalid,
                            uint64_t big, uint64_t *result);
bool vive_video_ssim_output(uint64_t host, uint64_t *code);
bool vive_video_ssim_scores(const uint8_t *row, size_t row_len, uint8_t *means, size_t means_len,
                            uint64_t count, uint64_t big);
bool vive_video_ssim_job(uint64_t job, uint64_t index, uint64_t jobs, uint64_t components);
bool vive_video_ssim_event(const uint8_t *widths, size_t widths_len, const uint8_t *heights,
                           size_t heights_len, const uint8_t *weights, size_t weights_len,
                           const uint8_t *map, size_t map_len, const uint8_t *labels, size_t labels_len,
                           uint8_t *means, size_t means_len, uint8_t *running, size_t running_len,
                           uint64_t host, uint64_t count, uint64_t threads, uint64_t rgb, uint64_t stats,
                           uint64_t previous_frame, uint64_t big, uint64_t prior, uint64_t bug,
                           uint64_t *status);
bool vive_video_ssim_release(const uint8_t *running, size_t running_len, const uint8_t *map,
                             size_t map_len, const uint8_t *labels, size_t labels_len, uint64_t host,
                             uint64_t count, uint64_t threads, uint64_t rgb, uint64_t frame_count,
                             uint64_t total_bits, uint64_t scores, uint64_t scratch, uint64_t stats,
                             uint64_t big);

bool vss_stdout(uint64_t h);
bool vss_open(uint64_t h, uint64_t *code);
bool vss_install_event(uint64_t h);
bool vss_mismatch(uint64_t h);
bool vss_directory(uint64_t h, uint64_t kind, uint64_t count);
bool vss_reserve(uint64_t h, uint64_t kind, uint64_t i, uint64_t count, uint64_t width);
bool vss_release(uint64_t h, uint64_t kind, uint64_t i);
bool vss_free_table(uint64_t h, uint64_t kind);
bool vss_close(uint64_t h);
bool vss_uninit_sync(uint64_t h);
bool vss_init_sync(uint64_t h, uint64_t *code);
bool vss_copy_timing(uint64_t h);
bool vss_configure_sync(uint64_t h, uint64_t *code);
bool vss_clock(uint64_t h, uint64_t *different);
bool vss_warn_clock(uint64_t h);
bool vss_frames(uint64_t h, uint64_t *code, uint64_t *disabled, uint64_t *ref, uint64_t *warn);
bool vss_warn_color(uint64_t h);
bool vss_channel(uint64_t h, uint64_t c, uint64_t index, uint64_t jobs);
bool vss_execute(uint64_t h, uint64_t jobs);
bool vss_add_row(uint8_t *means, size_t size, uint64_t h, uint64_t job);
bool vss_meta(uint64_t h, uint64_t key, uint64_t letter, uint64_t bits);
bool vss_stats_begin(uint64_t h, uint64_t n);
bool vss_stats_value(uint64_t h, uint64_t c, uint64_t value);
bool vss_stats_end(uint64_t h, uint64_t score, uint64_t db);
bool vss_commit(uint64_t h, uint64_t frames, uint64_t total);
bool vss_forward(uint64_t h, uint64_t *code);
bool vss_discard(uint64_t h);
bool vss_summary_component(uint64_t h, uint64_t ch, uint64_t mean, uint64_t db);
bool vss_summary_end(uint64_t h, uint64_t mean, uint64_t db);
#endif
