/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vpx_encode_frames.h"

typedef struct VpxMetadata {
    AVCodecContext *avctx;
    AVFifo *fifo, **owner;
    const AVFrame *frame;
    AVPacket *packet;
    FrameData fd;
} VpxMetadata;

static void frame_data_uninit(FrameData *fd)
{
    av_buffer_unref(&fd->frame_opaque_ref);
    av_buffer_unref(&fd->hdr10_plus);
}

static void vpx_copy_bytes(const void *source, size_t len, void *out)
{
    av_assert0(vive_vpx_copy_payload(source, len, out, len));
}

static av_cold void free_coded_frame(struct FrameListData *frame)
{
    av_freep(&frame->buf);
    av_free(frame);
}

bool ff_vive_vpx_list_next(uint64_t node, uint64_t *next)
{
    const struct FrameListData *frame = (const struct FrameListData *)(uintptr_t)node;
    *next = (uintptr_t)frame->next;
    return true;
}

bool ff_vive_vpx_free_node(uint64_t node)
{
    free_coded_frame((struct FrameListData *)(uintptr_t)node);
    return true;
}

static av_cold void free_frame_list(struct FrameListData *list)
{
    av_assert0(vive_vpx_frame_list_clear((uintptr_t)list));
}

bool ff_vive_vpx_hold_hdr(uint64_t handle, uint64_t *status)
{
    VpxMetadata *m = (VpxMetadata *)(uintptr_t)handle;
    const AVFrameSideData *sd = av_frame_get_side_data(m->frame, AV_FRAME_DATA_DYNAMIC_HDR_PLUS);
    *status = 0;
    if (sd) {
        m->fd.hdr10_plus = av_buffer_ref(sd->buf);
        if (!m->fd.hdr10_plus) *status = (int64_t)AVERROR(ENOMEM);
    }
    return true;
}

bool ff_vive_vpx_hold_opaque(uint64_t handle, uint64_t *status)
{
    VpxMetadata *m = (VpxMetadata *)(uintptr_t)handle;
    *status = (int64_t)av_buffer_replace(&m->fd.frame_opaque_ref, m->frame->opaque_ref);
    return true;
}

bool ff_vive_vpx_metadata_put(uint64_t handle, uint64_t *status)
{
    VpxMetadata *m = (VpxMetadata *)(uintptr_t)handle;
    *status = (int64_t)av_fifo_write(m->fifo, &m->fd, 1);
    return true;
}

bool ff_vive_vpx_metadata_evict(uint64_t handle, uint64_t warn, uint64_t *status)
{
    VpxMetadata *m = (VpxMetadata *)(uintptr_t)handle;
    FrameData old;
    if (warn) av_log(m->avctx, AV_LOG_WARNING, "FIFO full, will drop a front element\n");
    int ret = av_fifo_read(m->fifo, &old, 1);
    if (ret >= 0) frame_data_uninit(&old);
    *status = (int64_t)ret;
    return true;
}

bool ff_vive_vpx_metadata_release(uint64_t handle)
{
    VpxMetadata *m = (VpxMetadata *)(uintptr_t)handle;
    frame_data_uninit(&m->fd);
    return true;
}

bool ff_vive_vpx_metadata_peek(uint64_t handle, uint64_t *present, uint64_t *pts)
{
    VpxMetadata *m = (VpxMetadata *)(uintptr_t)handle;
    *present = av_fifo_peek(m->fifo, &m->fd, 1, 0) >= 0;
    *pts = m->fd.pts;
    return true;
}

bool ff_vive_vpx_metadata_discard(uint64_t handle, uint64_t reason)
{
    VpxMetadata *m = (VpxMetadata *)(uintptr_t)handle;
    if (reason == 1)
        av_log(m->avctx, AV_LOG_WARNING, "Mismatching timestamps: libvpx %"PRId64" queued %"PRId64"; this is a bug, please report it\n",
               m->packet->pts, m->fd.pts);
    else if (reason == 2)
        av_log(m->avctx, AV_LOG_DEBUG, "Dropped frame with pts %"PRId64"\n", m->fd.pts);
    av_fifo_drain2(m->fifo, 1);
    frame_data_uninit(&m->fd);
    return true;
}

bool ff_vive_vpx_metadata_attach(uint64_t handle, uint64_t copy, uint64_t *status)
{
    VpxMetadata *m = (VpxMetadata *)(uintptr_t)handle;
    AVPacket *pkt = m->packet;
    pkt->duration = m->fd.duration;
    if (copy) {
        pkt->opaque = m->fd.frame_opaque;
        pkt->opaque_ref = m->fd.frame_opaque_ref;
        m->fd.frame_opaque_ref = NULL;
    }
    *status = 0;
    if (m->fd.hdr10_plus) {
        uint8_t *data = av_packet_new_side_data(pkt, AV_PKT_DATA_DYNAMIC_HDR10_PLUS, m->fd.hdr10_plus->size);
        if (data) vpx_copy_bytes(m->fd.hdr10_plus->data, m->fd.hdr10_plus->size, data);
        else *status = (int64_t)AVERROR(ENOMEM);
    }
    return true;
}

bool ff_vive_vpx_free_fifo(uint64_t handle)
{
    VpxMetadata *m = (VpxMetadata *)(uintptr_t)handle;
    av_fifo_freep2(m->owner);
    return true;
}

static av_cold void fifo_free(AVFifo **fifo)
{
    VpxMetadata m = { .fifo = *fifo, .owner = fifo };
    av_assert0(vive_vpx_metadata_clear((uintptr_t)&m));
}

static int encoder_can_drop_frames(AVCodecContext *avctx)
{
    VPxContext *ctx = avctx->priv_data;
    uint64_t yes;
    av_assert0(vive_vpx_may_drop((uint32_t)ctx->drop_threshold, ctx->screen_content_mode, &yes));
    return yes;
}

static int frame_data_submit(AVCodecContext *avctx, AVFifo *fifo, const AVFrame *frame)
{
    VPxContext *ctx = avctx->priv_data;
    VpxMetadata m = { .avctx = avctx, .fifo = fifo, .frame = frame,
                      .fd = { .pts = frame->pts, .duration = frame->duration, .frame_opaque = frame->opaque } };
    uint64_t status;
    av_assert0(vive_vpx_metadata_submit((uintptr_t)&m, IS_VP9(avctx), ctx->encoder.config.enc->g_bit_depth,
               avctx->color_trc == AVCOL_TRC_SMPTE2084, !!(avctx->flags & AV_CODEC_FLAG_COPY_OPAQUE),
               !!frame->opaque_ref, (int64_t)AVERROR(ENOSPC), &status));
    return (int)(int64_t)status;
}

static int frame_data_apply(AVCodecContext *avctx, AVFifo *fifo, AVPacket *pkt)
{
    VpxMetadata m = { .avctx = avctx, .fifo = fifo, .packet = pkt };
    uint64_t status;
    av_assert0(vive_vpx_metadata_apply((uintptr_t)&m, pkt->pts, encoder_can_drop_frames(avctx),
                                       !!(avctx->flags & AV_CODEC_FLAG_COPY_OPAQUE), &status));
    return (int)(int64_t)status;
}
