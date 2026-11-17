/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_hvcc.h>

typedef struct FFViveHevcConfig {
    const uint8_t *data;
    HEVCParamSets *sets;
    HEVCSEI *sei;
    int *is_nalff, *length_size;
    int display_window;
    void *logctx;
    H2645Packet packet;
    H2645NAL *nal;
} FFViveHevcConfig;

static inline FFViveHevcConfig *hvcc(uint64_t job)
{
    return (FFViveHevcConfig *)(uintptr_t)job;
}

bool ff_vive_hvcc_mode(uint64_t job, uint64_t mode)
{
    *hvcc(job)->is_nalff = mode;
    return true;
}

bool ff_vive_hvcc_width(uint64_t job, uint64_t width)
{
    *hvcc(job)->length_size = width;
    return true;
}

bool ff_vive_hvcc_current_width(uint64_t job, uint64_t *width)
{
    *width = (uint32_t)*hvcc(job)->length_size;
    return true;
}

bool ff_vive_hvcc_split(uint64_t job, uint64_t start, uint64_t length, uint64_t mode,
                        uint64_t width, uint64_t *status, uint64_t *count)
{
    FFViveHevcConfig *j = hvcc(job);
    j->packet = (H2645Packet){ 0 };
    int flags = H2645_FLAG_SMALL_PADDING | (mode ? H2645_FLAG_IS_NALFF : 0);
    const uint8_t *data = start ? j->data + start : j->data;
    *status = (uint32_t)ff_h2645_packet_split(&j->packet, data, length, j->logctx, width, AV_CODEC_ID_HEVC, flags);
    *count = j->packet.nb_nals;
    return true;
}

bool ff_vive_hvcc_select(uint64_t job, uint64_t i, uint64_t *kind)
{
    FFViveHevcConfig *j = hvcc(job);
    j->nal = &j->packet.nals[i];
    *kind = j->nal->type;
    return true;
}

bool ff_vive_hvcc_vps(uint64_t job, uint64_t *status)
{
    FFViveHevcConfig *j = hvcc(job);
    *status = (uint32_t)ff_hevc_decode_nal_vps(&j->nal->gb, j->logctx, j->sets);
    return true;
}

bool ff_vive_hvcc_sps(uint64_t job, uint64_t *status)
{
    FFViveHevcConfig *j = hvcc(job);
    *status = (uint32_t)ff_hevc_decode_nal_sps(&j->nal->gb, j->logctx, j->sets,
                                               j->nal->nuh_layer_id, j->display_window);
    return true;
}

bool ff_vive_hvcc_pps(uint64_t job, uint64_t *status)
{
    FFViveHevcConfig *j = hvcc(job);
    *status = (uint32_t)ff_hevc_decode_nal_pps(&j->nal->gb, j->logctx, j->sets);
    return true;
}

bool ff_vive_hvcc_sei(uint64_t job, uint64_t *status)
{
    FFViveHevcConfig *j = hvcc(job);
    *status = (uint32_t)ff_hevc_decode_nal_sei(&j->nal->gb, j->logctx, j->sei, j->sets, j->nal->type);
    return true;
}

bool ff_vive_hvcc_ignore(uint64_t job, uint64_t kind)
{
    av_log(hvcc(job)->logctx, AV_LOG_VERBOSE, "Ignoring NAL type %d in extradata\n", (int)kind);
    return true;
}

bool ff_vive_hvcc_uninit(uint64_t job)
{
    ff_h2645_packet_uninit(&hvcc(job)->packet);
    return true;
}

bool ff_vive_hvcc_bad_length(uint64_t job, uint64_t *status)
{
    av_log(hvcc(job)->logctx, AV_LOG_ERROR, "Invalid NAL unit size in extradata.\n");
    *status = (uint32_t)AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_hvcc_bad_array(uint64_t job, uint64_t kind, uint64_t index)
{
    av_log(hvcc(job)->logctx, AV_LOG_ERROR, "Decoding nal unit %d %d from hvcC failed\n", (int)kind, (int)index);
    return true;
}

int ff_hevc_decode_extradata(const uint8_t *data, int size, HEVCParamSets *ps, HEVCSEI *sei,
                             int *is_nalff, int *nal_length_size, int err_recognition,
                             int apply_defdispwin, void *logctx)
{
    FFViveHevcConfig j = { .data = data, .sets = ps, .sei = sei, .is_nalff = is_nalff,
                           .length_size = nal_length_size, .display_window = apply_defdispwin, .logctx = logctx };
    uint64_t ret;
    return vive_hevc_read_configuration(data, size, (uintptr_t)&j, !!(err_recognition & AV_EF_EXPLODE),
                                        &ret) ? (int32_t)ret : AVERROR_INVALIDDATA;
}
