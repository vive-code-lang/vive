/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg n8.1.1 ProRes decoder. Copyright 2010–2011 Maxim Poliakovski and Elvis Presley. */
#include "planes.h"
#include "libavutil/pixdesc.h"

typedef struct ProresPlaneJob {
    AVCodecContext *avctx;
    SliceContext *slice;
    AVPacket *packet;
    int16_t *blocks;
    const int16_t *quant[3];
    GetBitContext bits;
    int error;
} ProresPlaneJob;

static bool pr_plane_status(ProresPlaneJob *j, int result)
{
    if (result < 0)
        j->error = result;
    return result >= 0;
}

bool ff_vive_pr_plane_clear(uint64_t job, uint64_t index)
{
    ProresPlaneJob *j = (void *)(uintptr_t)job;
    const ProresContext *ctx = j->avctx->priv_data;
    ctx->bdsp.clear_block(j->blocks + 64 * index);
    return true;
}

bool ff_vive_pr_plane_dc(uint64_t job, uint64_t at, uint64_t size, uint64_t count)
{
    ProresPlaneJob *j = (void *)(uintptr_t)job;
    init_get_bits(&j->bits, j->slice->data + at, (unsigned)size << 3);
    return pr_plane_status(j, decode_dc_coeffs(&j->bits, j->blocks, count));
}

bool ff_vive_pr_plane_ac(uint64_t job, uint64_t count)
{
    ProresPlaneJob *j = (void *)(uintptr_t)job;
    return pr_plane_status(j, decode_ac_coeffs(j->avctx, &j->bits, j->blocks, count));
}

bool ff_vive_pr_plane_put(uint64_t job, uint64_t plane, uint64_t offset, uint64_t stride,
                          uint64_t index)
{
    ProresPlaneJob *j = (void *)(uintptr_t)job;
    const ProresContext *ctx = j->avctx->priv_data;
    uint8_t *dst = ctx->frame->data[plane] + (ptrdiff_t)offset;
    ctx->prodsp.idct_put((uint16_t *)dst, (ptrdiff_t)stride, j->blocks + 64 * index,
                         j->quant[plane]);
    return true;
}

bool ff_vive_pr_plane_alpha(uint64_t job, uint64_t at, uint64_t size,
                            uint64_t offset, uint64_t stride)
{
    ProresPlaneJob *j = (void *)(uintptr_t)job;
    const uint8_t *src = j->slice->data + at;
#if CONFIG_LIBVIVE_PRORES_ALPHA
    int ret = prores_alpha_slice(j->avctx, j->packet, j->slice, src, size);
    if (ret < 0)
        j->slice->ret = ret;
    return pr_plane_status(j, ret);
#else
    const ProresContext *ctx = j->avctx->priv_data;
    if (ctx->frame->data[3] && size)
        decode_slice_alpha(ctx, (uint16_t *)(ctx->frame->data[3] + (ptrdiff_t)offset),
                           (int)stride, src, size, j->slice->mb_count);
    return true;
#endif
}

bool ff_vive_pr_plane_invalid(uint64_t job)
{
    ProresPlaneJob *j = (void *)(uintptr_t)job;
    av_log(j->avctx, AV_LOG_ERROR, "invalid plane data size\n");
    return true;
}

static int prores_vive_slice_thread(AVCodecContext *avctx, void *arg, int jobnr, int threadnr)
{
    ProresContext *ctx = avctx->priv_data;
    SliceContext *slice = &ctx->slices[jobnr];
    AVFrame *pic = ctx->frame;
    const AVPixFmtDescriptor *format = av_pix_fmt_desc_get(avctx->pix_fmt);
    LOCAL_ALIGNED_32(int16_t, blocks, [8 * 4 * 64]);
    LOCAL_ALIGNED_16(int16_t, luma_q, [64]);
    LOCAL_ALIGNED_16(int16_t, chroma_q, [64]);
    ProresPlaneJob j = { .avctx = avctx, .slice = slice, .packet = arg, .blocks = blocks,
                         .quant = { luma_q, chroma_q, chroma_q }, .error = AVERROR_INVALIDDATA };
    slice->ret = -1;
    if (!vive_prores_render_slice((uintptr_t)&j, slice->data, slice->data_size,
                                  ctx->qmat_luma, 64, ctx->qmat_chroma, 64,
                                  (uint8_t *)luma_q, 64 * sizeof(*luma_q),
                                  (uint8_t *)chroma_q, 64 * sizeof(*chroma_q),
                                  slice->mb_x, slice->mb_y, slice->mb_count,
                                  ctx->frame_type, ctx->first_field, !!(pic->flags & AV_FRAME_FLAG_TOP_FIELD_FIRST),
                                  !format->log2_chroma_w, pic->linesize[0], pic->linesize[1],
                                  pic->linesize[2], pic->linesize[3],
                                  !!(avctx->flags & AV_CODEC_FLAG_GRAY), ctx->alpha_info, HAVE_BIGENDIAN))
        return j.error;
    slice->ret = 0;
    return 0;
}
