/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Copyright (c) 2010, Google, Inc. FFmpeg libavcodec/libvpxenc.c.
 */
typedef struct VpxStoredPacket {
    AVCodecContext *avctx;
    struct FrameListData *frame, *alpha;
    AVPacket *packet;
    enum AVPictureType pict_type;
} VpxStoredPacket;

bool ff_vive_vpx_output_buffer(uint64_t handle, uint64_t *status)
{
    VpxStoredPacket *s = (VpxStoredPacket *)(uintptr_t)handle;
    *status = (int64_t)ff_get_encode_buffer(s->avctx, s->packet, s->frame->sz, 0);
    return true;
}

bool ff_vive_vpx_output_data(uint64_t handle)
{
    VpxStoredPacket *s = (VpxStoredPacket *)(uintptr_t)handle;
    AVPacket *p = s->packet;
    uint64_t flags, type;
    vpx_copy_bytes(s->frame->buf, p->size, p->data);
    p->pts = p->dts = s->frame->pts;
    av_assert0(vive_vpx_packet_flags(p->flags, s->frame->flags, VPX_FRAME_IS_KEY, AV_PKT_FLAG_KEY,
                                     AV_PICTURE_TYPE_I, AV_PICTURE_TYPE_P, &flags, &type));
    p->flags = flags; s->pict_type = type;
    return true;
}

bool ff_vive_vpx_output_stats(uint64_t handle, uint64_t has_sse)
{
    VpxStoredPacket *s = (VpxStoredPacket *)(uintptr_t)handle;
    VPxContext *ctx = s->avctx->priv_data;
    int quality;
    if (vpx_codec_control(&ctx->encoder, VP8E_GET_LAST_QUANTIZER_64, &quality) != VPX_CODEC_OK) quality = 0;
    ff_encode_add_stats_side_data(s->packet, quality * FF_QP2LAMBDA, s->frame->sse + 1, has_sse ? 3 : 0, s->pict_type);
    if (has_sse) {
        av_assert0(vive_vpx_accumulate_error((const uint8_t *)s->frame->sse, sizeof(s->frame->sse),
                   (uint8_t *)s->avctx->error, sizeof(s->avctx->error), HAVE_BIGENDIAN));
        s->frame->have_sse = 0;
    }
    return true;
}

bool ff_vive_vpx_output_alpha(uint64_t handle, uint64_t *status)
{
    VpxStoredPacket *s = (VpxStoredPacket *)(uintptr_t)handle;
    size_t size = s->alpha->sz + 8;
    uint8_t *data = av_packet_new_side_data(s->packet, AV_PKT_DATA_MATROSKA_BLOCKADDITIONAL, size);
    if (!data) {
        av_packet_unref(s->packet); *status = (int64_t)AVERROR(ENOMEM);
    } else {
        av_assert0(vive_vpx_alpha_payload(s->alpha->buf, s->alpha->sz, data, size)); *status = 0;
    }
    return true;
}

bool ff_vive_vpx_output_finish(uint64_t handle, uint64_t *status, uint64_t *size)
{
    VpxStoredPacket *s = (VpxStoredPacket *)(uintptr_t)handle;
    VPxContext *ctx = s->avctx->priv_data;
    *status = (int64_t)frame_data_apply(s->avctx, ctx->fifo, s->packet); *size = s->packet->size;
    return true;
}

static int storeframe(AVCodecContext *avctx, struct FrameListData *frame, struct FrameListData *alpha, AVPacket *pkt)
{
    VpxStoredPacket s = { .avctx = avctx, .frame = frame, .alpha = alpha, .packet = pkt };
    uint64_t result;
    av_assert0(vive_vpx_store_frame((uintptr_t)&s, !!frame->have_sse, !!alpha, &result));
    return (int)(int64_t)result;
}

typedef struct VpxFrameQueue {
    AVCodecContext *avctx;
    vpx_codec_ctx_t *encoder;
    struct FrameListData **list, **tail;
    AVPacket *out;
    vpx_codec_iter_t iter;
    const vpx_codec_cx_pkt_t *current;
} VpxFrameQueue;

static void cx_pktcpy(struct FrameListData *dst, const vpx_codec_cx_pkt_t *src, VPxContext *ctx)
{
    uint64_t have, pending;
    dst->pts = src->data.frame.pts; dst->flags = src->data.frame.flags;
    dst->sz = src->data.frame.sz; dst->buf = src->data.frame.buf;
    av_assert0(vive_vpx_move_sse((const uint8_t *)ctx->sse, sizeof(ctx->sse),
               (uint8_t *)dst->sse, sizeof(dst->sse), ctx->have_sse, !!(dst->flags & VPX_FRAME_IS_INVISIBLE), &have, &pending));
    dst->have_sse = have; ctx->have_sse = pending;
}

bool ff_vive_vpx_queue_front(uint64_t handle, uint64_t *size)
{
    VpxFrameQueue *q = (VpxFrameQueue *)(uintptr_t)handle;
    *size = (int64_t)storeframe(q->avctx, *q->list, NULL, q->out);
    return true;
}

static void vpx_pop_frame(struct FrameListData **list)
{
    struct FrameListData *frame = *list;
    *list = frame->next; free_coded_frame(frame);
}

bool ff_vive_vpx_queue_pop(uint64_t handle)
{
    VpxFrameQueue *q = (VpxFrameQueue *)(uintptr_t)handle;
    vpx_pop_frame(q->list);
    return true;
}

bool ff_vive_vpx_sdk_packet(uint64_t handle, uint64_t *found, uint64_t *kind)
{
    VpxFrameQueue *q = (VpxFrameQueue *)(uintptr_t)handle;
    q->current = vpx_codec_get_cx_data(q->encoder, &q->iter);
    *found = !!q->current; *kind = q->current ? q->current->kind : 0;
    return true;
}

bool ff_vive_vpx_direct_packet(uint64_t handle, uint64_t *size)
{
    VpxFrameQueue *q = (VpxFrameQueue *)(uintptr_t)handle;
    VPxContext *ctx = q->avctx->priv_data;
    struct FrameListData frame;
    av_assert0(!ctx->coded_frame_list);
    cx_pktcpy(&frame, q->current, ctx);
    *size = (int64_t)storeframe(q->avctx, &frame, NULL, q->out);
    return true;
}

bool ff_vive_vpx_link_next(uint64_t link, uint64_t *next)
{
    struct FrameListData **p = (struct FrameListData **)(uintptr_t)link;
    *next = *p ? (uintptr_t)&(*p)->next : 0;
    return true;
}

bool ff_vive_vpx_link_frame(uint64_t link, uint64_t node, uint64_t *tail)
{
    struct FrameListData **p = (struct FrameListData **)(uintptr_t)link;
    struct FrameListData *f = (struct FrameListData *)(uintptr_t)node;
    *p = f; f->next = NULL; *tail = (uintptr_t)&f->next;
    return true;
}

bool ff_vive_vpx_retain_packet(uint64_t handle, uint64_t *status)
{
    VpxFrameQueue *q = (VpxFrameQueue *)(uintptr_t)handle;
    struct FrameListData *frame = av_malloc(sizeof(*frame));
    *status = (int64_t)AVERROR(ENOMEM);
    if (!frame) {
        av_log(q->avctx, AV_LOG_ERROR, "Frame queue element alloc failed\n");
        return true;
    }
    cx_pktcpy(frame, q->current, q->avctx->priv_data);
    frame->buf = av_malloc(frame->sz);
    if (!frame->buf) {
        av_log(q->avctx, AV_LOG_ERROR, "Data buffer alloc (%zu bytes) failed\n", frame->sz);
        av_free(frame);
        return true;
    }
    uint64_t next;
    vpx_copy_bytes(q->current->data.frame.buf, frame->sz, frame->buf);
    av_assert0(vive_vpx_append_frame((uintptr_t)q->tail, (uintptr_t)frame, &next));
    q->tail = (struct FrameListData **)(uintptr_t)next; *status = 0;
    return true;
}

bool ff_vive_vpx_save_statistics(uint64_t handle, uint64_t *status)
{
    VpxFrameQueue *q = (VpxFrameQueue *)(uintptr_t)handle;
    VPxContext *ctx = q->avctx->priv_data;
    struct vpx_fixed_buf *s = &ctx->twopass_stats;
    const struct vpx_fixed_buf *block = &q->current->data.twopass_stats;
    uint8_t *grown = av_fast_realloc(s->buf, &ctx->twopass_stats_size, s->sz + block->sz);
    if (grown) {
        s->buf = grown; vpx_copy_bytes(block->buf, block->sz, grown + s->sz);
        s->sz += block->sz; *status = 0;
    } else {
        av_freep(&s->buf); s->sz = 0;
        av_log(q->avctx, AV_LOG_ERROR, "Stat buffer realloc failed\n"); *status = (int64_t)AVERROR(ENOMEM);
    }
    return true;
}

bool ff_vive_vpx_save_psnr(uint64_t handle)
{
    VpxFrameQueue *q = (VpxFrameQueue *)(uintptr_t)handle;
    VPxContext *ctx = q->avctx->priv_data;
    av_assert0(!ctx->have_sse);
    vpx_copy_bytes(q->current->data.psnr.sse, sizeof(ctx->sse), ctx->sse);
    ctx->have_sse = 1;
    return true;
}

static int queue_frames(AVCodecContext *avctx, vpx_codec_ctx_t *encoder, struct FrameListData **list, AVPacket *output)
{
    VPxContext *ctx = avctx->priv_data;
    VpxFrameQueue q = { .avctx = avctx, .encoder = encoder, .list = list, .tail = list, .out = output };
    uint64_t size;
    av_assert0(vive_vpx_drain_packets((uintptr_t)&q, ctx->is_alpha, !!*list, !!output, VPX_CODEC_CX_FRAME_PKT,
                                      VPX_CODEC_STATS_PKT, VPX_CODEC_PSNR_PKT, &size));
    return (int)(int64_t)size;
}
