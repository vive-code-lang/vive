/* SPDX-License-Identifier: LGPL-2.1-or-later
 * D3D12 AV1 hardware acceleration, copyright (c) 2022–2023 Wu Jianhua. */
#include "av1_windows_submission_api.h"

typedef struct AV1D3D12Driver {
    AVCodecContext *avctx;
    AV1DecodePictureContext *pic;
    D3D12_VIDEO_DECODE_INPUT_STREAM_ARGUMENTS *args;
    ID3D12Resource *resource;
} AV1D3D12Driver;

static int update_input_arguments(AVCodecContext *, D3D12_VIDEO_DECODE_INPUT_STREAM_ARGUMENTS *, ID3D12Resource *);

static int av1_d3d12_op(AV1WindowsJob *j, AV1WindowsOp op, unsigned a, unsigned b)
{
    AV1D3D12Driver *d = j->driver;
    D3D12AV1DecodeContext *priv = D3D12_AV1_DECODE_CONTEXT(d->avctx);
    D3D12VADecodeContext *ctx = D3D12VA_DECODE_CONTEXT(d->avctx);
    const AV1DecContext *h = d->avctx->priv_data;
    switch (op) {
    case AV1_WIN_FILL:
        av_assert0(d->pic);
        ctx->used_mask = 0;
        return ff_dxva2_av1_fill_picture_parameters(d->avctx, (AVDXVAContext *)ctx, &d->pic->pp);
    case AV1_WIN_RESERVE:
        if (a > ctx->bitstream_size || !priv->bitstream_buffer) return AVERROR(EINVAL);
        *j->stream = priv->bitstream_buffer;
        j->mapped = priv->bitstream_buffer + b;
        j->capacity = ctx->bitstream_size - b;
        return 0;
    case AV1_WIN_PUBLISH: {
        D3D12_VIDEO_DECODE_INPUT_STREAM_ARGUMENTS *in = d->args;
        if (in->NumFrameArguments >= FF_ARRAY_ELEMS(in->FrameArguments)) return AVERROR(EINVAL);
        D3D12_VIDEO_DECODE_FRAME_ARGUMENT *arg = &in->FrameArguments[in->NumFrameArguments++];
        arg->Type = D3D12_VIDEO_DECODE_ARGUMENT_TYPE_SLICE_CONTROL;
        arg->Size = sizeof(*d->pic->tiles) * d->pic->tile_count;
        arg->pData = d->pic->tiles;
        in->CompressedBitstream = (D3D12_VIDEO_DECODE_COMPRESSED_BITSTREAM){
            .pBuffer = d->resource, .Size = a
        };
        return 0;
    }
    case AV1_WIN_MAP: {
        void *ptr = NULL;
        if (FAILED(ID3D12Resource_Map(d->resource, 0, NULL, &ptr))) {
            av_log(d->avctx, AV_LOG_ERROR, "Failed to map D3D12 Buffer resource!\n");
            return AVERROR(EINVAL);
        }
        j->mapped = ptr;
        j->capacity = ctx->bitstream_size;
        return 0;
    }
    case AV1_WIN_UNMAP:
        ID3D12Resource_Unmap(d->resource, 0, NULL);
        return 0;
    case AV1_WIN_SHORT: return AVERROR(EINVAL);
    case AV1_WIN_FINISH:
        return ff_d3d12va_common_end_frame(d->avctx, h->cur_frame.f, &d->pic->pp, sizeof(d->pic->pp),
                                           NULL, 0, update_input_arguments);
    case AV1_WIN_INIT:
        ctx->cfg.DecodeProfile = D3D12_VIDEO_DECODE_PROFILE_AV1_PROFILE0;
        ctx->max_num_ref = a;
        return ff_d3d12va_decode_init(d->avctx);
    case AV1_WIN_CACHED: return !!priv->bitstream_buffer;
    case AV1_WIN_ALLOCATE:
        priv->bitstream_buffer = av_malloc(ff_d3d12va_get_suitable_max_bitstream_size(d->avctx));
        return priv->bitstream_buffer ? 0 : AVERROR(ENOMEM);
    case AV1_WIN_FREE:
        av_freep(&priv->bitstream_buffer);
        return 0;
    case AV1_WIN_CLOSE: return ff_d3d12va_decode_uninit(d->avctx);
    default: av_unreachable("wrong AV1 decoder operation"); return -1;
    }
}

static AV1WindowsJob av1_d3d12_job(AV1D3D12Driver *d, AVCodecContext *avctx)
{
    const AV1DecContext *h = avctx->priv_data;
    d->avctx = avctx;
    d->pic = h ? h->cur_frame.hwaccel_picture_private : NULL;
    return (AV1WindowsJob){ .driver = d, .invoke = av1_d3d12_op, AV1_WIN_PICTURE(d->pic) };
}

static int d3d12va_av1_start_frame(AVCodecContext *avctx, av_unused const AVBufferRef *ref,
                                   av_unused const uint8_t *buffer, av_unused uint32_t size)
{
    AV1D3D12Driver d;
    AV1WindowsJob j = av1_d3d12_job(&d, avctx);
    AV1_WIN_RETURN(start, (uintptr_t)&j, !!D3D12VA_DECODE_CONTEXT(avctx), 1);
}

static int d3d12va_av1_decode_slice(AVCodecContext *avctx, const uint8_t *buffer, uint32_t size)
{
    AV1D3D12Driver d;
    AV1WindowsJob j = av1_d3d12_job(&d, avctx);
    const AV1DecContext *h = avctx->priv_data;
    AV1_WIN_SLICE(&j, h, d.pic, buffer, size);
}

static int update_input_arguments(AVCodecContext *avctx, D3D12_VIDEO_DECODE_INPUT_STREAM_ARGUMENTS *args,
                                  ID3D12Resource *buffer)
{
    AV1D3D12Driver d = { .args = args, .resource = buffer };
    AV1WindowsJob j = av1_d3d12_job(&d, avctx);
    j.source = d.pic->bitstream;
    j.source_size = d.pic->bitstream_size;
    AV1_WIN_RETURN(submit, (uintptr_t)&j, 0, j.source_size);
}

static int d3d12va_av1_end_frame(AVCodecContext *avctx)
{
    AV1D3D12Driver d;
    AV1WindowsJob j = av1_d3d12_job(&d, avctx);
    AV1_WIN_RETURN(finish, (uintptr_t)&j, d.pic->bitstream_size, 0);
}

static av_cold int d3d12va_av1_decode_init(AVCodecContext *avctx)
{
    AV1D3D12Driver d;
    AV1WindowsJob j = av1_d3d12_job(&d, avctx);
    AV1_WIN_RETURN(init, (uintptr_t)&j, (uint32_t)avctx->profile, AV_PROFILE_AV1_MAIN,
                   FF_ARRAY_ELEMS(((DXVA_PicParams_AV1 *)0)->RefFrameMapTextureIndex));
}

static av_cold int d3d12va_av1_decode_uninit(AVCodecContext *avctx)
{
    AV1D3D12Driver d;
    AV1WindowsJob j = av1_d3d12_job(&d, avctx);
    AV1_WIN_RETURN(close, (uintptr_t)&j, 1);
}
