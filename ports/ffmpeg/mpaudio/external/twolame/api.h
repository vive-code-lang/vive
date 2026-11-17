/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_TWOLAME_API_H
#define VIVE_MPA_TWOLAME_API_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

bool ff_vive_tw_release(uint64_t);
bool vive_mpa_twolame_close(uint64_t x0);
bool ff_vive_tw_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tw_flush(uint64_t, uint64_t *);
bool ff_vive_tw_float_stereo(uint64_t, uint64_t *);
bool ff_vive_tw_float_planes(uint64_t, uint64_t *);
bool ff_vive_tw_short_stereo(uint64_t, uint64_t *);
bool ff_vive_tw_short_planes(uint64_t, uint64_t *);
bool ff_vive_tw_bad_format(uint64_t, uint64_t);
bool ff_vive_tw_sample_time(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tw_packet_duration(uint64_t, uint64_t);
bool ff_vive_tw_packet_pts(uint64_t, uint64_t);
bool ff_vive_tw_packet_time(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_tw_next_pts(uint64_t, uint64_t);
bool ff_vive_tw_shrink(uint64_t, uint64_t);
bool vive_mpa_twolame_encode(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t *result0, uint64_t *result1);
bool ff_vive_tw_frame_shape(uint64_t, uint64_t, uint64_t);
bool ff_vive_tw_create(uint64_t, uint64_t *);
bool ff_vive_tw_verbosity(uint64_t, uint64_t);
bool ff_vive_tw_mode(uint64_t, uint64_t);
bool ff_vive_tw_psymodel(uint64_t, uint64_t);
bool ff_vive_tw_energy_levels(uint64_t, uint64_t);
bool ff_vive_tw_error_protection(uint64_t, uint64_t);
bool ff_vive_tw_copyright(uint64_t, uint64_t);
bool ff_vive_tw_original(uint64_t, uint64_t);
bool ff_vive_tw_num_channels(uint64_t, uint64_t);
bool ff_vive_tw_in_samplerate(uint64_t, uint64_t);
bool ff_vive_tw_out_samplerate(uint64_t, uint64_t);
bool ff_vive_tw_remember_rate(uint64_t, uint64_t);
bool ff_vive_tw_vbr(uint64_t, uint64_t);
bool ff_vive_tw_vbr_level(uint64_t, uint64_t);
bool ff_vive_tw_log_warning(uint64_t);
bool ff_vive_tw_bitrate(uint64_t, uint64_t);
bool ff_vive_tw_configure(uint64_t, uint64_t *);
bool vive_mpa_twolame_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t *result);
#endif
