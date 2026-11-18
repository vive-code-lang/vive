/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_windows_submit.h"

typedef struct VP9DXVAReferences {
    const AVCodecContext *avctx;
    AVDXVAContext *ctx;
} VP9DXVAReferences;

bool ff_vive_vp9_dxva_surface(uint64_t handle, uint64_t slot, uint64_t current,
                              uint64_t *present, uint64_t *id, uint64_t *width, uint64_t *height)
{
    const VP9DXVAReferences *r = (const VP9DXVAReferences *)(uintptr_t)handle;
    const VP9SharedContext *s = r->avctx->priv_data;
    const AVFrame *f = current ? s->frames[CUR_FRAME].tf.f : s->refs[slot].f;
    *present = !!f;
    *id = f ? ff_dxva2_get_surface_index(r->avctx, r->ctx, f, current) : 0;
    *width = f ? f->width : 0;
    *height = f ? f->height : 0;
    return true;
}

int ff_dxva2_vp9_fill_picture_parameters(const AVCodecContext *avctx, AVDXVAContext *ctx, DXVA_PicParams_VP9 *pp)
{
    const VP9SharedContext *s = avctx->priv_data;
    const VP9BitstreamHeader *h = &s->h;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(avctx->sw_pix_fmt);
    if (!desc)
        return -1;
    VP9DXVAReferences refs = { avctx, ctx };
    unsigned *sequence = ff_dxva2_get_report_id(avctx, ctx);
    uint64_t report, accepted;
    av_assert0(vive_vp9_dxva_picture((uint8_t *)pp, sizeof(*pp), (const uint8_t *)h->lf_delta.ref, sizeof(h->lf_delta.ref),
               (const uint8_t *)h->lf_delta.mode, sizeof(h->lf_delta.mode), h->profile, h->keyframe,
               h->invisible, h->errorres, desc->log2_chroma_w, desc->log2_chroma_h, h->refreshctx,
               h->parallelmode, h->intraonly, h->framectxid, h->resetctx, h->highprecisionmvs,
               avctx->width, avctx->height, desc->comp[0].depth, desc->comp[1].depth, h->filtermode,
               h->filter.level, h->filter.sharpness, h->lf_delta.enabled, h->lf_delta.updated,
               h->use_last_frame_mvs, h->yac_qi, h->ydc_qdelta, h->uvdc_qdelta, h->uvac_qdelta,
               h->tiling.log2_tile_cols, h->tiling.log2_tile_rows, h->uncompressed_header_size,
               h->compressed_header_size, *sequence, &report));
    av_assert0(vive_vp9_dxva_references((uint8_t *)pp, sizeof(*pp), h->refidx, sizeof(h->refidx),
               h->signbias, sizeof(h->signbias), (uintptr_t)&refs, &accepted) && accepted);
#define VP9_SEG_OFFSET(field) (offsetof(VP9BitstreamHeader, segmentation.feat[0].field) - \
                               offsetof(VP9BitstreamHeader, segmentation.feat[0]))
    av_assert0(vive_vp9_dxva_segments((uint8_t *)&pp->stVP9Segments, sizeof(pp->stVP9Segments),
               h->segmentation.prob, sizeof(h->segmentation.prob), h->segmentation.pred_prob,
               sizeof(h->segmentation.pred_prob), (const uint8_t *)h->segmentation.feat, sizeof(h->segmentation.feat),
               h->segmentation.enabled, h->segmentation.update_map, h->segmentation.temporal,
               h->segmentation.absolute_vals, sizeof(h->segmentation.feat[0]),
               VP9_SEG_OFFSET(q_val), VP9_SEG_OFFSET(lf_val), VP9_SEG_OFFSET(ref_val)));
#undef VP9_SEG_OFFSET
    *sequence = report;
    return 0;
}

bool ff_vive_vp9_dxva_map(uint64_t handle, uint64_t *status)
{
    VP9WindowsSubmit *op = (VP9WindowsSubmit *)(uintptr_t)handle;
    *status = (uint32_t)op->map(op);
    return true;
}

bool ff_vive_vp9_dxva_copy(uint64_t handle, uint64_t padded, uint64_t *status, uint64_t *size)
{
    VP9WindowsSubmit *op = (VP9WindowsSubmit *)(uintptr_t)handle;
    uint64_t fits;
    *size = 0;
    if (op->mapped) {
        av_assert0(vive_vp9_dxva_payload(op->source, op->slice->SliceBytesInBuffer, op->mapped,
                   op->capacity, padded, size, &fits));
        if (fits) {
            *status = 0;
            return true;
        }
    }
    av_log(op->avctx, AV_LOG_ERROR, "Failed to build bitstream");
    *status = (uint32_t)op->short_buffer_error;
    return true;
}

bool ff_vive_vp9_dxva_unmap(uint64_t handle, uint64_t *status)
{
    VP9WindowsSubmit *op = (VP9WindowsSubmit *)(uintptr_t)handle;
    *status = (uint32_t)op->unmap(op);
    return true;
}

bool ff_vive_vp9_dxva_publish(uint64_t handle, uint64_t size, uint64_t *status)
{
    VP9WindowsSubmit *op = (VP9WindowsSubmit *)(uintptr_t)handle;
    *status = (uint32_t)op->publish(op, size);
    return true;
}

typedef struct VP9LegacySubmission {
    AVDXVAContext *ctx;
    DECODER_BUFFER_DESC *bitstream, *control;
    unsigned type;
} VP9LegacySubmission;

static int vp9_legacy_map(VP9WindowsSubmit *op)
{
    VP9LegacySubmission *d = op->driver;
    void *data = NULL;
    unsigned size = 0;
    HRESULT hr = E_FAIL;
#if CONFIG_D3D11VA
    if (ff_dxva2_is_d3d11(op->avctx)) {
        d->type = D3D11_VIDEO_DECODER_BUFFER_BITSTREAM;
        hr = ID3D11VideoContext_GetDecoderBuffer(D3D11VA_CONTEXT(d->ctx)->video_context,
                 D3D11VA_CONTEXT(d->ctx)->decoder, d->type, &size, &data);
    }
#endif
#if CONFIG_DXVA2
    if (op->avctx->pix_fmt == AV_PIX_FMT_DXVA2_VLD) {
        d->type = DXVA2_BitStreamDateBufferType;
        hr = IDirectXVideoDecoder_GetBuffer(DXVA2_CONTEXT(d->ctx)->decoder, d->type, &data, &size);
    }
#endif
    op->mapped = data;
    op->capacity = size;
    return FAILED(hr) ? -1 : 0;
}

static int vp9_legacy_unmap(VP9WindowsSubmit *op)
{
    VP9LegacySubmission *d = op->driver;
#if CONFIG_D3D11VA
    if (ff_dxva2_is_d3d11(op->avctx))
        return FAILED(ID3D11VideoContext_ReleaseDecoderBuffer(D3D11VA_CONTEXT(d->ctx)->video_context,
                      D3D11VA_CONTEXT(d->ctx)->decoder, d->type)) ? -1 : 0;
#endif
#if CONFIG_DXVA2
    return FAILED(IDirectXVideoDecoder_ReleaseBuffer(DXVA2_CONTEXT(d->ctx)->decoder, d->type)) ? -1 : 0;
#else
    return -1;
#endif
}

static int vp9_legacy_publish(VP9WindowsSubmit *op, unsigned size)
{
    VP9LegacySubmission *d = op->driver;
    unsigned kind = 0;
#if CONFIG_D3D11VA
    if (ff_dxva2_is_d3d11(op->avctx)) {
        D3D11_VIDEO_DECODER_BUFFER_DESC *desc = d->bitstream;
        memset(desc, 0, sizeof(*desc));
        desc->BufferType = d->type;
        desc->DataSize = size;
        kind = D3D11_VIDEO_DECODER_BUFFER_SLICE_CONTROL;
    }
#endif
#if CONFIG_DXVA2
    if (op->avctx->pix_fmt == AV_PIX_FMT_DXVA2_VLD) {
        DXVA2_DecodeBufferDesc *desc = d->bitstream;
        memset(desc, 0, sizeof(*desc));
        desc->CompressedBufferType = d->type;
        desc->DataSize = size;
        kind = DXVA2_SliceControlBufferType;
    }
#endif
    /* Padding belongs to this submission. Keep the source slice length
     * available for a retry after a driver rejects the descriptor. */
    DXVA_Slice_VPx_Short submitted = *op->slice;
    submitted.SliceBytesInBuffer = size;
    return ff_dxva2_commit_buffer(op->avctx, d->ctx, d->control, kind, &submitted, sizeof(submitted), 0);
}

static int commit_bitstream_and_slice_buffer(AVCodecContext *avctx, DECODER_BUFFER_DESC *bs, DECODER_BUFFER_DESC *sc)
{
    VP9SharedContext *s = avctx->priv_data;
    struct vp9_dxva2_picture_context *pic = s->frames[CUR_FRAME].hwaccel_picture_private;
    VP9LegacySubmission driver = { DXVA_CONTEXT(avctx), bs, sc };
    VP9WindowsSubmit op = { .avctx = avctx, .driver = &driver, .map = vp9_legacy_map,
        .unmap = vp9_legacy_unmap, .publish = vp9_legacy_publish, .source = pic->bitstream,
        .slice = &pic->slice, .short_buffer_error = -1 };
    return vp9_windows_submit(&op, 1);
}
