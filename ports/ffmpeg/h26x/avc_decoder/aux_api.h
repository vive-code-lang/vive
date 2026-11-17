/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_DECODER_AUX_H
#define VIVE_AVC_DECODER_AUX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vdca_sps(uint64_t, uint64_t *);
bool vdca_sps_reorder(uint64_t, uint64_t *);
bool vdca_er_position(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdca_er_ref(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vdca_er_notice(uint64_t, uint64_t);
bool vdca_er_fill(uint64_t, uint64_t, uint64_t);
bool vdca_er_frame_mode(uint64_t, uint64_t, uint64_t);
bool vdca_er_decode(uint64_t);
bool vdca_band_layout(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vdca_band_call(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdca_green_line(uint64_t, uint64_t, uint64_t);
bool vdca_green_metrics(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdca_metric_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_reorder_count(uint64_t, uint64_t *);
bool vive_avc_draw_band(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_avc_er_cache(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_avc_er_macroblock(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_avc_green_metadata(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
#endif
