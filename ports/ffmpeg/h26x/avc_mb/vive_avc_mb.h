/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_MB_H
#define VIVE_FFMPEG_AVC_MB_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_mb_border(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_avc_mb_exchange(uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_avc_mb_inverse(uint64_t, uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_avc_mb_motion(uint64_t, uint64_t, uint64_t);
bool vive_avc_mb_pcm_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t);
bool vive_avc_mb_predict(uint64_t, uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const
    uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t);
bool vive_avc_mb_reconstruct(uint64_t, uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t);
#endif
bool vv_amb_slice(uint64_t, uint64_t, uint64_t *);
bool vv_amb_exchange(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_amb_place(uint64_t, uint64_t, uint64_t);
bool vv_amb_prefetch(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_amb_strides(uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_amb_list_count(uint64_t, uint64_t);
bool vv_amb_filter(uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_amb_predict_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_amb_inverse_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_amb_chroma_pred(uint64_t, uint64_t, uint64_t);
bool vv_amb_inter(uint64_t, uint64_t, uint64_t);
bool vv_amb_receive_pcm(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_amb_chroma_clear(uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_amb_chroma_dc(uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_amb_chroma_add(uint64_t);
bool vv_amb_pred8(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_amb_pred4(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_amb_repeat_sample(uint64_t, uint64_t, uint64_t *);
bool vv_amb_pred16(uint64_t, uint64_t);
bool vv_amb_idct(uint64_t, uint64_t, uint64_t);
bool vv_amb_luma_dc(uint64_t);
bool vv_amb_idct_plane(uint64_t, uint64_t);
bool vv_amc_view(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
    uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vv_amc_vector(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vv_amc_field(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vv_amc_weights(uint64_t, uint64_t *, uint64_t *);
bool vv_amc_implicit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vv_amc_weights_at(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vv_amc_prepare(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_amc_extend(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t);
bool vv_amc_qpel(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t);
bool vv_amc_chroma(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t);
bool vv_amc_weight(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_amc_biweight(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_amc_prefetch(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vv_amc_sub(uint64_t, uint64_t, uint64_t *);
bool vv_amc_wait(uint64_t);

#endif
