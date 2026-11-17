/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_VIDEO_PSNR_H
#define VIVE_FFMPEG_VIDEO_PSNR_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_psnr_line_bytes(uint64_t depth, uint64_t *sample_bytes);
bool vive_psnr_sse8(const uint8_t *master, size_t master_bytes, const uint8_t *reference,
                    size_t reference_bytes, uint64_t *score);
bool vive_psnr_sse16(const uint8_t *master, size_t master_bytes, const uint8_t *reference,
                     size_t reference_bytes, uint64_t big, uint64_t *score);
bool vive_psnr_packed16(const uint8_t *master, size_t master_bytes, const uint8_t *reference,
                        size_t reference_bytes, uint64_t *score);
bool vive_psnr_tile(const uint8_t *master, size_t master_bytes, const uint8_t *reference,
                    size_t reference_bytes, uint64_t origin_a, uint64_t step_a, uint64_t origin_b,
                    uint64_t step_b, uint64_t rows, uint64_t width, uint64_t sample_bytes, uint64_t big,
                    uint64_t *score);
bool vive_psnr_geometry(uint8_t *state, size_t state_bytes, const uint8_t *depths, size_t depths_bytes,
                        const uint8_t *mapping, size_t mapping_bytes, uint64_t count, uint64_t width,
                        uint64_t height, uint64_t shift_x, uint64_t shift_y, uint64_t rgb);
bool vive_psnr_open(uint64_t context, uint8_t *state, size_t state_bytes, const uint8_t *path,
                    size_t path_bytes, uint64_t present, uint64_t version, uint64_t extra_max,
                    uint64_t invalid, uint64_t *status);
bool vive_psnr_reference(uint64_t context, uint64_t master_w, uint64_t master_h, uint64_t reference_w,
                         uint64_t reference_h, uint64_t threads, uint64_t components, uint64_t invalid,
                         uint64_t oom, uint64_t *status);
bool vive_psnr_output_link(uint64_t context, uint64_t *status);
bool vive_psnr_slice(uint64_t job, const uint8_t *state, size_t state_bytes, uint64_t worker, uint64_t jobs);
bool vive_psnr_event(uint64_t job, uint8_t *state, size_t state_bytes, uint64_t threads, uint64_t has_file,
                     uint64_t version, uint64_t extra_max, uint64_t *status);
bool vive_psnr_close(uint64_t context, uint64_t job, const uint8_t *state, size_t state_bytes,
                     uint64_t threads, uint64_t has_scores, uint64_t close_file);

bool vps_allocate_scores(uint64_t, uint64_t, uint64_t);
bool vps_bad_size(uint64_t);
bool vps_bad_version(uint64_t);
bool vps_character(uint64_t, uint64_t);
bool vps_close_file(uint64_t);
bool vps_copy_link(uint64_t);
bool vps_decimal(uint64_t, uint64_t);
bool vps_distance(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vps_execute(uint64_t, uint64_t);
bool vps_free_frame(uint64_t);
bool vps_free_scores(uint64_t, uint64_t);
bool vps_free_table(uint64_t);
bool vps_get_frames(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vps_layout(uint64_t);
bool vps_metadata(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool vps_number(uint64_t, uint64_t);
bool vps_read_score(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vps_send(uint64_t, uint64_t, uint64_t *);
bool vps_set_event(uint64_t);
bool vps_start_file(uint64_t, uint64_t, uint64_t *);
bool vps_store_score(uint64_t, uint64_t, uint64_t, uint64_t);
bool vps_summary_log(uint64_t, uint64_t, uint64_t, uint64_t);
bool vps_summary_part(uint64_t, uint64_t, uint64_t);
bool vps_sync_clear(uint64_t);
bool vps_sync_config(uint64_t, uint64_t *);
bool vps_sync_init(uint64_t, uint64_t *);
bool vps_table(uint64_t, uint64_t);
bool vps_text(uint64_t, const uint8_t *, size_t);
bool vps_time_base(uint64_t, uint64_t *);
bool vps_warn_range(uint64_t);
bool vps_warn_time(uint64_t);
#endif
