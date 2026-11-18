/* SPDX-License-Identifier: LGPL-2.1-or-later
 * DXVA2 AV1 hardware acceleration, copyright (c) 2020 Hendrik Leppkes. */
#include "av1_windows_submission_api.h"

_Static_assert(sizeof(TileGroupInfo) == 12 && offsetof(TileGroupInfo, tile_row) == 8 &&
               offsetof(TileGroupInfo, tile_column) == 10, "AV1 input tile layout");
_Static_assert(sizeof(DXVA_Tile_AV1) == 16 && offsetof(DXVA_Tile_AV1, anchor_frame) == 14,
               "DXVA AV1 tile layout");

typedef struct AV1LegacyDriver {
    AVCodecContext *avctx;
    struct av1_dxva2_picture_context *pic;
    DECODER_BUFFER_DESC *bitstream, *control;
    unsigned type;
} AV1LegacyDriver;

static int commit_bitstream_and_slice_buffer(AVCodecContext *, DECODER_BUFFER_DESC *, DECODER_BUFFER_DESC *);

static int av1_legacy_map(AV1LegacyDriver *d, AV1WindowsJob *job)
{
    AVDXVAContext *ctx = DXVA_CONTEXT(d->avctx);
    void *data = NULL;
    unsigned size = 0;
    HRESULT hr = E_FAIL;
#if CONFIG_D3D11VA
    if (ff_dxva2_is_d3d11(d->avctx)) {
        d->type = D3D11_VIDEO_DECODER_BUFFER_BITSTREAM;
        hr = ID3D11VideoContext_GetDecoderBuffer(D3D11VA_CONTEXT(ctx)->video_context,
                     D3D11VA_CONTEXT(ctx)->decoder, d->type, &size, &data);
    }
#endif
#if CONFIG_DXVA2
    if (d->avctx->pix_fmt == AV_PIX_FMT_DXVA2_VLD) {
        d->type = DXVA2_BitStreamDateBufferType;
        hr = IDirectXVideoDecoder_GetBuffer(DXVA2_CONTEXT(ctx)->decoder, d->type, &data, &size);
    }
#endif
    job->mapped = data;
    job->capacity = size;
    return FAILED(hr) ? -1 : 0;
}

static int av1_legacy_unmap(AV1LegacyDriver *d)
{
    AVDXVAContext *ctx = DXVA_CONTEXT(d->avctx);
#if CONFIG_D3D11VA
    if (ff_dxva2_is_d3d11(d->avctx))
        return FAILED(ID3D11VideoContext_ReleaseDecoderBuffer(D3D11VA_CONTEXT(ctx)->video_context,
                            D3D11VA_CONTEXT(ctx)->decoder, d->type)) ? -1 : 0;
#endif
#if CONFIG_DXVA2
    return FAILED(IDirectXVideoDecoder_ReleaseBuffer(DXVA2_CONTEXT(ctx)->decoder, d->type)) ? -1 : 0;
#else
    return -1;
#endif
}

static int av1_legacy_publish(AV1LegacyDriver *d, unsigned size)
{
    unsigned kind = 0;
#if CONFIG_D3D11VA
    if (ff_dxva2_is_d3d11(d->avctx)) {
        D3D11_VIDEO_DECODER_BUFFER_DESC *desc = d->bitstream;
        *desc = (D3D11_VIDEO_DECODER_BUFFER_DESC){ .BufferType = d->type, .DataSize = size };
        kind = D3D11_VIDEO_DECODER_BUFFER_SLICE_CONTROL;
    }
#endif
#if CONFIG_DXVA2
    if (d->avctx->pix_fmt == AV_PIX_FMT_DXVA2_VLD) {
        DXVA2_DecodeBufferDesc *desc = d->bitstream;
        *desc = (DXVA2_DecodeBufferDesc){ .CompressedBufferType = d->type, .DataSize = size };
        kind = DXVA2_SliceControlBufferType;
    }
#endif
    return ff_dxva2_commit_buffer(d->avctx, DXVA_CONTEXT(d->avctx), d->control, kind,
                                  d->pic->tiles, sizeof(*d->pic->tiles) * d->pic->tile_count, 0);
}

static int av1_legacy_op(AV1WindowsJob *j, AV1WindowsOp op, unsigned a, unsigned b)
{
    AV1LegacyDriver *d = j->driver;
    struct AV1DXVAContext *priv = d->avctx->internal->hwaccel_priv_data;
    const AV1DecContext *h = d->avctx->priv_data;
    switch (op) {
    case AV1_WIN_FILL:
        av_assert0(d->pic);
        return ff_dxva2_av1_fill_picture_parameters(d->avctx, DXVA_CONTEXT(d->avctx), &d->pic->pp);
    case AV1_WIN_RESERVE: {
        void *ptr = av_fast_realloc(priv->bitstream_cache, &priv->bitstream_allocated, a);
        if (!ptr) return AVERROR(ENOMEM);
        *j->stream = priv->bitstream_cache = ptr;
        j->mapped = priv->bitstream_cache + b;
        j->capacity = priv->bitstream_allocated - b;
        return 0;
    }
    case AV1_WIN_MAP: return av1_legacy_map(d, j);
    case AV1_WIN_UNMAP: return av1_legacy_unmap(d);
    case AV1_WIN_PUBLISH: return av1_legacy_publish(d, a);
    case AV1_WIN_SHORT:
        av_log(d->avctx, AV_LOG_ERROR, "Bitstream size exceeds hardware buffer");
        return -1;
    case AV1_WIN_FINISH:
        return ff_dxva2_common_end_frame(d->avctx, h->cur_frame.f, &d->pic->pp, sizeof(d->pic->pp),
                                         NULL, 0, commit_bitstream_and_slice_buffer);
    case AV1_WIN_FREE:
        av_freep(&priv->bitstream_cache);
        priv->bitstream_allocated = 0;
        return 0;
    case AV1_WIN_CLOSE: return ff_dxva2_decode_uninit(d->avctx);
    default: av_unreachable("wrong AV1 decoder operation"); return -1;
    }
}

bool ff_vive_av1_win_error(uint64_t handle, uint64_t reason, uint64_t *status)
{
    AV1WindowsJob *j = (void *)(uintptr_t)handle;
    switch (reason) {
    case 0: *status = (uint32_t)AVERROR(ENOSYS); break;
    case 1: *status = (uint32_t)AVERROR_INVALIDDATA; break;
    case 2: *status = (uint32_t)AVERROR(ENOMEM); break;
    case 3: *status = (uint32_t)j->invoke(j, AV1_WIN_SHORT, 0, 0); break;
    default: *status = (uint32_t)AVERROR(EINVAL); break;
    }
    return true;
}

static AV1WindowsJob av1_legacy_job(AV1LegacyDriver *d, AVCodecContext *avctx)
{
    const AV1DecContext *h = avctx->priv_data;
    d->avctx = avctx;
    d->pic = h ? h->cur_frame.hwaccel_picture_private : NULL;
    return (AV1WindowsJob){ .driver = d, .invoke = av1_legacy_op, AV1_WIN_PICTURE(d->pic) };
}

static int dxva2_av1_start_frame(AVCodecContext *avctx, av_unused const AVBufferRef *ref,
                                 av_unused const uint8_t *buffer, av_unused uint32_t size)
{
    AV1LegacyDriver d;
    AVDXVAContext *ctx = DXVA_CONTEXT(avctx);
    AV1WindowsJob j = av1_legacy_job(&d, avctx);
    AV1_WIN_RETURN(start, (uintptr_t)&j, !!DXVA_CONTEXT_VALID(avctx, ctx), 0);
}

static int dxva2_av1_decode_slice(AVCodecContext *avctx, const uint8_t *buffer, uint32_t size)
{
    AV1LegacyDriver d;
    AV1WindowsJob j = av1_legacy_job(&d, avctx);
    const AV1DecContext *h = avctx->priv_data;
    AV1_WIN_SLICE(&j, h, d.pic, buffer, size);
}

static int commit_bitstream_and_slice_buffer(AVCodecContext *avctx, DECODER_BUFFER_DESC *bs, DECODER_BUFFER_DESC *sc)
{
    AV1LegacyDriver d = { .bitstream = bs, .control = sc };
    AV1WindowsJob j = av1_legacy_job(&d, avctx);
    j.source = d.pic->bitstream;
    j.source_size = d.pic->bitstream_size;
    AV1_WIN_RETURN(submit, (uintptr_t)&j, 1, j.source_size);
}

static int dxva2_av1_end_frame(AVCodecContext *avctx)
{
    AV1LegacyDriver d;
    AV1WindowsJob j = av1_legacy_job(&d, avctx);
    AV1_WIN_RETURN(finish, (uintptr_t)&j, d.pic->bitstream_size, 1);
}

static av_cold int dxva2_av1_uninit(AVCodecContext *avctx)
{
    AV1LegacyDriver d;
    AV1WindowsJob j = av1_legacy_job(&d, avctx);
    AV1_WIN_RETURN(close, (uintptr_t)&j, 0);
}
