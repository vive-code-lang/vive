/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_encode_device.h"

typedef struct VP9QSVReadback {
    AVCodecContext *avctx;
    QSVEncContext *q;
    mfxExtCodingOption2 co2;
    mfxExtCodingOption3 co3;
    mfxExtVP9Param vp9;
    mfxExtBuffer *buffers[3];
} VP9QSVReadback;

bool ff_vive_vp9_qsv_query(uint64_t handle, uint64_t second, uint64_t third, uint64_t stream, uint64_t count,
                           uint64_t *status, uint64_t *kilobytes, uint64_t *multiplier)
{
    VP9QSVReadback *job = (VP9QSVReadback *)(uintptr_t)handle;
    QSVEncContext *q = job->q;
    q->co2_idx = (int)(int64_t)second;
    q->co3_idx = (int)(int64_t)third;
    q->vp9_idx = (int)(int64_t)stream;
    if (q->co2_idx >= 0) job->buffers[q->co2_idx] = &job->co2.Header;
    if (q->co3_idx >= 0) job->buffers[q->co3_idx] = &job->co3.Header;
    if (q->vp9_idx >= 0) job->buffers[q->vp9_idx] = &job->vp9.Header;
    q->param.ExtParam = job->buffers;
    q->param.NumExtParam = count;
    const mfxStatus ret = MFXVideoENCODE_GetVideoParam(q->session, &q->param);
    *status = ret < 0 ? (int64_t)ff_qsv_print_error(job->avctx, ret, "Error calling GetVideoParam") : ret;
    *kilobytes = q->param.mfx.BufferSizeInKB;
    *multiplier = q->param.mfx.BRCParamMultiplier;
    return true;
}

bool ff_vive_vp9_qsv_accept(uint64_t handle, uint64_t capacity)
{
    VP9QSVReadback *job = (VP9QSVReadback *)(uintptr_t)handle;
    job->q->packet_size = (int32_t)capacity;
    dump_video_vp9_param(job->avctx, job->q, job->buffers);
    return true;
}

static int qsv_retrieve_enc_vp9_params(AVCodecContext *avctx, QSVEncContext *q)
{
    VP9QSVReadback job = {
        .avctx = avctx, .q = q,
        .co2.Header = { .BufferId = MFX_EXTBUFF_CODING_OPTION2, .BufferSz = sizeof(mfxExtCodingOption2) },
        .co3.Header = { .BufferId = MFX_EXTBUFF_CODING_OPTION3, .BufferSz = sizeof(mfxExtCodingOption3) },
        .vp9.Header = { .BufferId = MFX_EXTBUFF_VP9_PARAM, .BufferSz = sizeof(mfxExtVP9Param) },
    };
    uint64_t result;
    av_assert0(vive_vp9_qsv_readback((uintptr_t)&job, q->ver.Major, q->ver.Minor, &result));
    return (int)result;
}
