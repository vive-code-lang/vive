/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/buffer_internal.h"
#ifdef VIVE_EIGHTBPS_LOCAL
#include VIVE_EIGHTBPS_LOCAL
#else
#include <eightbps.h>
#endif

typedef struct EightBpsJob {
    AVCodecContext *codec;
    AVFrame *frame;
    AVPacket *packet;
} EightBpsJob;

static av_cold int decode_init(AVCodecContext *avctx)
{
    EightBpsContext *s = avctx->priv_data;
    uint64_t planes, format;
    s->avctx = avctx;
    if (!vive_eightbps_layout(avctx->bits_per_coded_sample, AV_PIX_FMT_PAL8, AV_PIX_FMT_GBRP,
                             AV_PIX_FMT_GBRAP, s->planemap, sizeof(s->planemap), &planes, &format)) {
        av_log(avctx, AV_LOG_ERROR, "Error: Unsupported color depth: %u.\n", avctx->bits_per_coded_sample);
        return AVERROR_INVALIDDATA;
    }
    s->planes = planes;
    avctx->pix_fmt = format;
    return 0;
}

bool ff_vive_eightbps_buffer(uint64_t job, uint64_t *status)
{
    EightBpsJob *j = (void *)(uintptr_t)job;
    *status = (int64_t)ff_get_buffer(j->codec, j->frame, 0);
    return true;
}

static AVBufferRef *plane_owner(AVFrame *frame, int i, size_t *origin)
{
    AVBufferRef *ref = av_frame_get_plane_buffer(frame, i);
    if (!ref || (ref->buffer->flags & AV_BUFFER_FLAG_READONLY))
        return NULL;
    *origin = (uintptr_t)frame->data[i] - (uintptr_t)ref->data;
    return *origin <= ref->size ? ref : NULL;
}

bool ff_vive_eightbps_plane(uint64_t job, uint64_t plane, uint64_t pos, uint64_t *next)
{
    EightBpsJob *j = (void *)(uintptr_t)job;
    EightBpsContext *s = j->codec->priv_data;
    int i = s->planemap[plane];
    size_t origin;
    AVBufferRef *ref = plane_owner(j->frame, i, &origin);
    if (!ref)
        return false;
    const uint8_t *packet = j->packet->data;
    size_t n = j->packet->size;
    AVBuffer *owner = ref->buffer;
    size_t src = (uintptr_t)packet - (uintptr_t)owner->data;
    int64_t stride = j->frame->linesize[i];
    if (src <= owner->size && n <= owner->size - src) {
        size_t begin = (uintptr_t)ref->data - (uintptr_t)owner->data;
        if (begin > owner->size || ref->size > owner->size - begin)
            return false;
        return vive_eightbps_owned_plane(NULL, 0, owner->data, owner->size, src, n, begin, begin + ref->size,
                                         begin + origin, stride, j->codec->height, plane, pos, next);
    }
    return vive_eightbps_plane(packet, n, ref->data, ref->size, origin, stride, j->codec->height,
                              plane, pos, next);
}

bool ff_vive_eightbps_palette(uint64_t job)
{
    EightBpsJob *j = (void *)(uintptr_t)job;
    EightBpsContext *s = j->codec->priv_data;
    size_t origin;
    AVBufferRef *ref = plane_owner(j->frame, 1, &origin);
    ff_copy_palette(s->pal, j->packet, j->codec);
    return ref && vive_eightbps_palette((const uint8_t *)s->pal, sizeof(s->pal),
                                        ref->data + origin, ref->size - origin);
}

static int decode_frame(AVCodecContext *avctx, AVFrame *frame, int *got_frame, AVPacket *packet)
{
    EightBpsContext *s = avctx->priv_data;
    EightBpsJob j = { avctx, frame, packet };
    uint64_t result;
    if (!vive_eightbps_frame((uintptr_t)&j, packet->size, avctx->width, avctx->height,
                             s->planes, avctx->bits_per_coded_sample, (int64_t)AVERROR_INVALIDDATA, &result))
        return AVERROR_INVALIDDATA;
    if ((int64_t)result >= 0)
        *got_frame = 1;
    return (int)result;
}
