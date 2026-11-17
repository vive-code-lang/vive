/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SNOW_ENCODER_LIFECYCLE_API_H
#define VIVE_SNOW_ENCODER_LIFECYCLE_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vsel_alloc_buffer(uint64_t, uint64_t, uint64_t *);
bool vsel_blocks(uint64_t, uint64_t *, uint64_t *);
bool vsel_channels(uint64_t, uint64_t, uint64_t);
bool vsel_common_end(uint64_t);
bool vsel_common_init(uint64_t, uint64_t *);
bool vsel_drop_edges(uint64_t);
bool vsel_drop_input(uint64_t);
bool vsel_drop_ref(uint64_t, uint64_t);
bool vsel_drop_scratch(uint64_t);
bool vsel_drop_stats(uint64_t);
bool vsel_edge_buffer(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsel_filter(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsel_frame_plane(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vsel_halfpel(uint64_t);
bool vsel_incompatible(uint64_t);
bool vsel_input_buffer(uint64_t, uint64_t *);
bool vsel_move_origin(uint64_t, uint64_t, uint64_t);
bool vsel_mpeg_dsp(uint64_t);
bool vsel_mv_penalty(uint64_t);
bool vsel_new_input(uint64_t, uint64_t *);
bool vsel_pass1(uint64_t, uint64_t);
bool vsel_qpel(uint64_t, uint64_t, uint64_t);
bool vsel_rate_end(uint64_t);
bool vsel_rate_fields(uint64_t, uint64_t);
bool vsel_rate_init(uint64_t, uint64_t *);
bool vsel_ref_arrays(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsel_refs(uint64_t, uint64_t);
bool vsel_resize(uint64_t, uint64_t, uint64_t);
bool vsel_scratch(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsel_set_codec(uint64_t, uint64_t, uint64_t, uint64_t);
bool vsel_start_me(uint64_t, uint64_t *);
bool vsel_stats(uint64_t, uint64_t, uint64_t *);
bool vsel_subsampling(uint64_t, uint64_t *);
bool vser_band(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vser_copy(uint64_t);
bool vser_decorrelate(uint64_t, uint64_t);
bool vser_estimate(uint64_t, uint64_t, uint64_t *);
bool vser_finish_coefficients(uint64_t);
bool vser_log2(uint64_t, uint64_t *);
bool vser_lrint(uint64_t, uint64_t *);
bool vser_sum(uint64_t, uint64_t, uint64_t *);
bool vser_update_q(uint64_t, uint64_t, uint64_t);
bool vser_variance(uint64_t, uint64_t, uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_snow_enc_band_sum(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_snow_enc_buffer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_snow_enc_close(uint64_t);
bool vive_snow_enc_copy_band(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_snow_enc_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_snow_enc_qlog(uint64_t, uint64_t *);
bool vive_snow_enc_ratecontrol(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
#endif
