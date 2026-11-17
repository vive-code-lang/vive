/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_bsf_audio_framing.h>

bool ff_vive_ahx_set_mp2(uint64_t parameters)
{
    ((AVCodecParameters *)(uintptr_t)parameters)->codec_id = AV_CODEC_ID_MP2;
    return true;
}

bool ff_vive_ahx_grow(uint64_t handle, uint64_t count, uint64_t *error)
{
    int ret = av_grow_packet((AVPacket *)(uintptr_t)handle, count);
    if (ret < 0)
        *error = -(int64_t)ret;
    return ret >= 0;
}

bool ff_vive_ahx_pad(uint64_t handle, uint64_t original)
{
    AVPacket *p = (AVPacket *)(uintptr_t)handle;
    return vive_bsf_ahx_pad(p->data, p->size, original);
}

bool ff_vive_ahx_unref(uint64_t handle)
{
    av_packet_unref((AVPacket *)(uintptr_t)handle);
    return true;
}

static av_cold int init(AVBSFContext *ctx)
{
    return vive_bsf_ahx_init((uintptr_t)ctx->par_out) ? 0 : AVERROR_INVALIDDATA;
}

static int filter(AVBSFContext *ctx, AVPacket *p)
{
    uint64_t error;
    return vive_bsf_ahx_packet((uintptr_t)ctx, (uintptr_t)p, &error)
           ? -(int)error : AVERROR_INVALIDDATA;
}
