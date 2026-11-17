/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MLP_ENCODER_H
#define VIVE_MLP_ENCODER_H
#include <stdbool.h>
#include <math.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mlp_encode_plane(const uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_mlp_plane_mask(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_mlp_zero_shift(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mlp_shift_plane(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_mlp_coeff_width(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
bool vive_mlp_encode_noise(uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mlp_choose_offsets(const uint8_t *, size_t, uint8_t *, size_t,
                             uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_mlp_codebook_path(const uint8_t *, size_t, uint8_t *, size_t,
                            uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_mlp_predict_block(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mlp_matrix_stats_init(uint8_t *, size_t);
bool vive_mlp_matrix_stats(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_mlp_choose_matrix(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_mlp_matrix_plane(uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mlp_write_major(uint8_t *, size_t, const uint8_t *, size_t, uint64_t);
bool vive_mlp_write_residuals(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                              uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mlp_write_restart(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_mlp_write_parameters(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
    const uint8_t *, size_t, const uint8_t *, size_t,
    uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_mlp_write_substream(uint64_t, uint8_t *, size_t, uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool mlpe_changed(uint64_t,uint64_t,uint64_t *);
bool mlpe_clear_check(uint64_t);
bool mlpe_accumulate_check(uint64_t);
bool mlpe_restart(uint64_t,uint8_t *,size_t,uint64_t,uint64_t *);
bool mlpe_parameters(uint64_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool mlpe_residuals(uint64_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t *);
bool mlpe_store_last(uint64_t raw, uint64_t last);
bool mlpe_store_index(uint64_t raw, uint64_t index);
bool mlpe_key_packet(uint64_t raw);
bool mlpe_reserve(uint64_t raw, uint64_t bytes, uint64_t *code);
bool mlpe_enqueue(uint64_t raw, uint64_t *code);
bool mlpe_major_parameters(uint64_t raw, uint64_t stream);
bool mlpe_replay_major(uint64_t raw, uint64_t *status);
bool mlpe_access_unit(uint64_t raw, uint64_t restart, uint64_t *bytes);
bool mlpe_advance_timing(uint64_t raw, uint64_t samples);
bool mlpe_add_frame(uint64_t raw, uint64_t shortfall, uint64_t samples);
bool mlpe_input_group(uint64_t raw, uint64_t stream);
bool mlpe_pending_size(uint64_t raw, uint64_t *frames);
bool mlpe_analysis_shape(uint64_t raw, uint64_t frames, uint64_t subblocks);
bool mlpe_reset_blocks(uint64_t raw, uint64_t stream, uint64_t index, uint64_t channels);
bool mlpe_analyze(uint64_t raw, uint64_t stream, uint64_t *status);
bool mlpe_seal_major(uint64_t raw);
bool mlpe_advance_frame(uint64_t raw);
bool mlpe_publish(uint64_t raw, uint64_t bytes, uint64_t samples);
bool vive_mlp_encode_lifecycle(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_mlp_encode_settings(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_mlp_stream_range(uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
bool vive_mlp_parameter_changes(const uint8_t *,size_t,const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool mlpe_block_shape(uint64_t job, uint64_t block, uint64_t size);
bool mlpe_copy_input(uint64_t job, uint64_t src, uint64_t dst, uint64_t offset, uint64_t count, uint64_t last);
bool mlpe_filter_limit(uint64_t job, uint64_t ch, uint64_t *limit);
bool mlpe_store_limit(uint64_t job, uint64_t ch, uint64_t limit);
bool mlpe_collect_pcm(uint64_t job, uint64_t ch, uint64_t index, uint64_t offset, uint64_t *n);
bool mlpe_fit_lpc(uint64_t job, uint64_t ch, uint64_t count, uint64_t limit,
                  uint64_t *order, uint64_t *shift);
bool mlpe_set_filter(uint64_t job, uint64_t ch, uint64_t order, uint64_t shift);
bool mlpe_disable_filter(uint64_t job, uint64_t ch);
bool mlpe_predict(uint64_t job, uint64_t ch, uint64_t *accepted);
bool mlpe_copy_matrix(uint64_t job, uint64_t index);
bool mlpe_copy_shifts(uint64_t job, uint64_t index, uint64_t matrices, uint64_t channels);
bool mlpe_copy_filters(uint64_t job, uint64_t index, uint64_t last);
bool mlpe_snapshot(uint64_t job, uint64_t index, uint64_t first, uint64_t last,
                   uint64_t matrices, uint64_t *shift, uint64_t *lsbs);
bool mlpe_width(uint64_t job, uint64_t index, uint64_t *bits);
bool mlpe_mark_changed(uint64_t job, uint64_t index);
bool mlpe_find_shifts(uint64_t);
bool mlpe_noise_planes(uint64_t);
bool mlpe_fit_matrix(uint64_t);
bool mlpe_rematrix(uint64_t);
bool mlpe_quantize(uint64_t);
bool mlpe_score_offsets(uint64_t);
bool mlpe_select_books(uint64_t);
bool vive_mlp_analyze_interval(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_mlp_replay_interval(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_mlp_major_snapshot(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_mlp_header_widths(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool mlpe_major_header(uint64_t, uint8_t *, size_t);
bool mlpe_stream_body(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_mlp_write_unit(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mlp_fit_model(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                        uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_mlp_reset_block(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_mlp_reset_channels(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
