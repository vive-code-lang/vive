/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_SEI_H
#define VIVE_FFMPEG_AVC_SEI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_sei_reset(uint64_t);
bool vive_avc_sei_stereo(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avc_sei_timing(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avc_sei_decode(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
bool ff_vive_avs_begin(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_avs_bits(uint64_t, uint64_t, uint64_t *);
bool ff_vive_avs_skip(uint64_t, uint64_t);
bool ff_vive_avs_ue(uint64_t, uint64_t, uint64_t *);
bool ff_vive_avs_left(uint64_t, uint64_t *);
bool ff_vive_avs_common(uint64_t, uint64_t, uint64_t *);
bool ff_vive_avs_log(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_avs_save_payload(uint64_t, uint64_t);
bool ff_vive_avs_recovery(uint64_t, uint64_t);
bool ff_vive_avs_sps(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_avs_delay(uint64_t, uint64_t, uint64_t);
bool ff_vive_avs_buffer_present(uint64_t);
bool ff_vive_avs_green_type(uint64_t, uint64_t);
bool ff_vive_avs_period(uint64_t, uint64_t);
bool ff_vive_avs_seconds(uint64_t, uint64_t);
bool ff_vive_avs_pictures(uint64_t, uint64_t);
bool ff_vive_avs_percent(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_avs_metric(uint64_t, uint64_t, uint64_t);
bool ff_vive_avs_reset(uint64_t, uint64_t, uint64_t);
bool ff_vive_avs_drop_common(uint64_t);
bool ff_vive_avs_tbits(uint64_t, uint64_t, uint64_t *);
bool ff_vive_avs_tskip(uint64_t, uint64_t);
bool ff_vive_avs_cpb_dpb(uint64_t, uint64_t, uint64_t);
bool ff_vive_avs_picture(uint64_t, uint64_t, uint64_t);
bool ff_vive_avs_num_clock(uint64_t, uint64_t);
bool ff_vive_avs_old_drop(uint64_t, uint64_t, uint64_t *);
bool ff_vive_avs_clock(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_avs_debug(uint64_t, uint64_t, uint64_t);

#endif
