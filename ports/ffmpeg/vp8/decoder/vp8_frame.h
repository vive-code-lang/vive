/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"
#include "libavcodec/decode.h"
#include "libavcodec/internal.h"
#include "vp8_picture.h"

typedef struct ViveDecoder {
    VP8Video video;
    AVFrame *buffers[5];
    int configured;
} ViveDecoder;

static void vive_vp8_frames_clear(ViveDecoder *s)
{
    for (int i = 0; i < 5; i++)
        av_frame_free(&s->buffers[i]);
    vp8_video_clear(&s->video);
}

static int vive_vp8_frame(ViveDecoder *s, AVCodecContext *avctx, AVFrame *out, int *got,
                          const AVPacket *pkt)
{
    uint64_t w, h, slot;
    VP8Packet header;
    const int discard = FFMAX(avctx->skip_frame, AVDISCARD_DEFAULT);
    const int filter = FFMAX(avctx->skip_loop_filter, AVDISCARD_DEFAULT);
    VP8Picture *picture;
    AVFrame *frame;
    int flags, ret;
    if (!vp8_packet_prepare(&header, s->video.config, pkt->data, pkt->size, AV_INPUT_BUFFER_PADDING_SIZE, discard))
        return AVERROR_INVALIDDATA;
    if (header.version > 3)
        av_log(avctx, AV_LOG_WARNING, "Unknown profile %d\n", (int)header.version);
    w = header.key ? header.w : avctx->width;
    h = header.key ? header.h : avctx->height;
    if (!s->configured || avctx->width != w || avctx->height != h) {
        static const enum AVPixelFormat formats[] = { AV_PIX_FMT_YUV420P, AV_PIX_FMT_NONE };
        if (avctx->width != w || avctx->height != h) {
            vive_vp8_frames_clear(s);
            if ((ret = ff_set_dimensions(avctx, w, h)) < 0)
                return ret;
        }
        if (!s->configured) {
            ret = ff_get_format(avctx, formats);
            if (ret < 0)
                return AVERROR(EINVAL);
            avctx->pix_fmt = ret;
            s->configured = 1;
        }
    }
    if (header.skip)
        return vp8_video_step(&s->video, &header, pkt->data, pkt->size, filter, &picture) == VP8_OK
               ? pkt->size : AVERROR_INVALIDDATA;
    if (!header.key && s->video.refs == UINT32_MAX)
        return AVERROR_INVALIDDATA;
    if (!(header.color & 2))
        avctx->colorspace = AVCOL_SPC_BT470BG;
    avctx->color_range = (header.color & 1) ? AVCOL_RANGE_JPEG : AVCOL_RANGE_MPEG;
    uint64_t used;
    if (!vive_vp8_live_slots(s->video.refs, &used))
        return AVERROR_BUG;
    for (int i = 0; i < 5; i++)
        if (!(used & (1u << i)))
            av_frame_free(&s->buffers[i]);
    if (!vive_vp8_free_slot(s->video.refs, &slot))
        return AVERROR_BUG;
    frame = av_frame_alloc();
    if (!frame)
        return AVERROR(ENOMEM);
    flags = header.referenced ? AV_GET_BUFFER_FLAG_REF : 0;
    ret = ff_get_buffer(avctx, frame, flags);
    if (ret < 0)
        goto fail;
    VP8Status status = vp8_video_step(&s->video, &header, pkt->data, pkt->size, filter, &picture);
    if (status != VP8_OK) {
        ret = status == VP8_NO_MEMORY ? AVERROR(ENOMEM) : AVERROR_INVALIDDATA;
        goto fail;
    }
    uint8_t *planes[] = { picture->y, picture->u, picture->v };
    for (int i = 0; i < 3; i++) {
        size_t width = i ? (picture->w + 1) / 2 : picture->w;
        size_t height = i ? (picture->h + 1) / 2 : picture->h;
        ptrdiff_t pitch = frame->linesize[i];
        size_t pitch_abs = pitch < 0 ? -pitch : pitch;
        size_t first = pitch < 0 ? (height - 1) * pitch_abs : 0;
        size_t backed = width + (height - 1) * pitch_abs;
        size_t block = i ? 8 : 16;
        if (!vive_vp8_picture_plane(planes[i], picture->blocks * block * block,
                                    frame->data[i] - first, backed, first, pitch,
                                    width, height, picture->cols, block, picture->complete)) {
            ret = AVERROR_INVALIDDATA;
            goto fail;
        }
    }
    frame->pict_type = header.key ? AV_PICTURE_TYPE_I : AV_PICTURE_TYPE_P;
    if (header.key)
        frame->flags |= AV_FRAME_FLAG_KEY;
    else
        frame->flags &= ~AV_FRAME_FLAG_KEY;
    s->buffers[slot] = frame;
    if (header.show) {
        if ((ret = av_frame_ref(out, frame)) < 0)
            return ret;
        *got = 1;
    }
    return pkt->size;
fail:
    /* Packet headers advance entropy and loop-filter state before libavcodec
     * asks the caller for a frame buffer. An allocation failure retains them. */
    memcpy(s->video.config, header.config, sizeof(header.config));
    av_frame_free(&frame);
    return ret;
}

