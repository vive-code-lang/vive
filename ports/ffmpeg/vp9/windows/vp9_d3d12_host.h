/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_windows_submit.h"

typedef struct VP9D3D12Submission {
    D3D12_VIDEO_DECODE_INPUT_STREAM_ARGUMENTS *arguments;
    ID3D12Resource *resource;
} VP9D3D12Submission;

static int vp9_d3d12_map(VP9WindowsSubmit *op)
{
    const VP9D3D12Submission *d = op->driver;
    void *mapped = NULL;
    if (FAILED(ID3D12Resource_Map(d->resource, 0, NULL, &mapped))) {
        av_log(op->avctx, AV_LOG_ERROR, "Failed to map D3D12 Buffer resource!\n");
        return AVERROR(EINVAL);
    }
    op->mapped = mapped;
    op->capacity = D3D12VA_DECODE_CONTEXT(op->avctx)->bitstream_size;
    return 0;
}

static int vp9_d3d12_unmap(VP9WindowsSubmit *op)
{
    const VP9D3D12Submission *d = op->driver;
    ID3D12Resource_Unmap(d->resource, 0, NULL);
    return 0;
}

static int vp9_d3d12_publish(VP9WindowsSubmit *op, unsigned size)
{
    const VP9D3D12Submission *d = op->driver;
    D3D12_VIDEO_DECODE_INPUT_STREAM_ARGUMENTS *in = d->arguments;
    D3D12_VIDEO_DECODE_FRAME_ARGUMENT *arg = &in->FrameArguments[in->NumFrameArguments++];
    arg->Type = D3D12_VIDEO_DECODE_ARGUMENT_TYPE_SLICE_CONTROL;
    arg->Size = sizeof(*op->slice);
    arg->pData = op->slice;
    in->CompressedBitstream = (D3D12_VIDEO_DECODE_COMPRESSED_BITSTREAM){ .pBuffer = d->resource, .Size = size };
    return 0;
}

static int update_input_arguments(AVCodecContext *avctx, D3D12_VIDEO_DECODE_INPUT_STREAM_ARGUMENTS *args,
                                  ID3D12Resource *resource)
{
    const VP9SharedContext *s = avctx->priv_data;
    VP9DecodePictureContext *p = s->frames[CUR_FRAME].hwaccel_picture_private;
    VP9D3D12Submission driver = { args, resource };
    VP9WindowsSubmit op = { .avctx = avctx, .driver = &driver, .map = vp9_d3d12_map,
        .unmap = vp9_d3d12_unmap, .publish = vp9_d3d12_publish, .source = p->bitstream,
        .slice = &p->slice, .short_buffer_error = AVERROR(EINVAL) };
    return vp9_windows_submit(&op, 0);
}
