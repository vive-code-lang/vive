/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/buffer_internal.h"
#include "bmp_adapter.h"

static const enum AVPixelFormat bmp_formats[] = {
    AV_PIX_FMT_BGRA, AV_PIX_FMT_BGR0, AV_PIX_FMT_ABGR, AV_PIX_FMT_0BGR,
    AV_PIX_FMT_ARGB, AV_PIX_FMT_0RGB, AV_PIX_FMT_RGBA, AV_PIX_FMT_RGB0,
    AV_PIX_FMT_BGR24, AV_PIX_FMT_RGB555, AV_PIX_FMT_RGB565, AV_PIX_FMT_RGB444,
    AV_PIX_FMT_PAL8, AV_PIX_FMT_GRAY8,
};

typedef struct BMPHeader {
    uint64_t declared, effective, offset, info, width, height, depth, comp, mask[4], status;
} BMPHeader;

static int bmp_header_error(AVCodecContext *ctx, BMPHeader *h, int size)
{
    switch (h->status) {
    case 1: av_log(ctx, AV_LOG_ERROR, "buf size too small (%d)\n", size); break;
    case 2: av_log(ctx, AV_LOG_ERROR, "bad magic number\n"); break;
    case 3: av_log(ctx, AV_LOG_ERROR, "invalid header size %u\n", (unsigned)h->offset); break;
    case 4: av_log(ctx, AV_LOG_ERROR, "Declared file size is less than header size (%u < %u)\n",
                   (unsigned)h->effective, (unsigned)h->offset); break;
    case 5: avpriv_report_missing_feature(ctx, "Information header size %u", (unsigned)h->info);
            return AVERROR_PATCHWELCOME;
    case 6: av_log(ctx, AV_LOG_ERROR, "invalid BMP header\n"); break;
    case 7: av_log(ctx, AV_LOG_ERROR, "BMP coding %d not supported\n", (int)h->comp); break;
    case 8: av_log(ctx, AV_LOG_ERROR, "Unknown bitfields %0"PRIX32" %0"PRIX32" %0"PRIX32"\n",
                   (uint32_t)h->mask[0], (uint32_t)h->mask[1], (uint32_t)h->mask[2]);
            return AVERROR(EINVAL);
    case 9: av_log(ctx, AV_LOG_ERROR, "Unknown palette for %u-colour BMP\n", 1U << h->depth); break;
    case 10: av_log(ctx, AV_LOG_ERROR, "depth %u not supported\n", (unsigned)h->depth); break;
    case 11: av_log(ctx, AV_LOG_ERROR, "unsupported pixel format\n"); break;
    }
    return AVERROR_INVALIDDATA;
}

static int bmp_prepare(AVCodecContext *ctx, const AVPacket *pkt, BMPHeader *h, int *line)
{
    uint64_t format, stride, missing;
    size_t physical = (size_t)pkt->size + AV_INPUT_BUFFER_PADDING_SIZE;
    if (pkt->buf) {
        size_t at = (uintptr_t)pkt->data - (uintptr_t)pkt->buf->data;
        if (at > pkt->buf->size || pkt->size > pkt->buf->size - at)
            return AVERROR_INVALIDDATA;
        physical = FFMIN(physical, pkt->buf->size - at);
    }
    if (!vive_bmp_decode_header(pkt->data, physical, pkt->size, &h->declared, &h->effective,
                                &h->offset, &h->info, &h->width, &h->height,
                                &h->depth, &h->comp, &h->mask[0], &h->mask[1],
                                &h->mask[2], &h->mask[3], &h->status))
        return AVERROR_INVALIDDATA;
    if (h->declared > pkt->size)
        av_log(ctx, AV_LOG_ERROR, "not enough data (%d < %u), trying to decode anyway\n",
               pkt->size, (unsigned)h->declared);
    if (h->status)
        return bmp_header_error(ctx, h, pkt->size);
    int height = (int32_t)h->height;
    int ret = ff_set_dimensions(ctx, (int32_t)h->width, height > 0 ? height : -(unsigned)height);
    if (ret < 0) {
        av_log(ctx, AV_LOG_ERROR, "Failed to set dimensions %d %d\n", (int32_t)h->width, height);
        return AVERROR_INVALIDDATA;
    }
    ctx->pix_fmt = AV_PIX_FMT_NONE;
    if (!vive_bmp_decode_format(h->depth, h->comp, h->offset, h->info, h->mask[0], h->mask[1],
                                h->mask[2], h->mask[3], &format, &h->status))
        return AVERROR_INVALIDDATA;
    if (h->status)
        return bmp_header_error(ctx, h, pkt->size);
    ctx->pix_fmt = bmp_formats[format];
    if (!vive_bmp_decode_layout(ctx->width, ctx->height, h->depth, h->comp, pkt->size - h->offset,
                                &stride, &missing)) {
        av_log(ctx, AV_LOG_ERROR, "not enough data (%d < %d)\n", (int)(pkt->size - h->offset),
               (int)((ctx->width * h->depth + 7) / 8 * ctx->height));
        return AVERROR_INVALIDDATA;
    }
    if (missing)
        av_log(ctx, AV_LOG_ERROR, "data size too small, assuming missing line alignment\n");
    *line = stride;
    return 0;
}

typedef struct BMPPlane {
    AVBufferRef *ref;
    size_t first, prefix, suffix_at;
} BMPPlane;

static int bmp_plane(AVFrame *frame, int i, const AVPacket *pkt, BMPPlane *v)
{
    AVBufferRef *ref = av_frame_get_plane_buffer(frame, i);
    if (!ref || (ref->buffer->flags & AV_BUFFER_FLAG_READONLY))
        return AVERROR_INVALIDDATA;
    uintptr_t base = (uintptr_t)ref->data, packet = (uintptr_t)pkt->data;
    size_t readable = (size_t)pkt->size + AV_INPUT_BUFFER_PADDING_SIZE;
    if (pkt->buf)
        readable = FFMIN(readable, pkt->buf->size - (packet - (uintptr_t)pkt->buf->data));
    v->ref = ref;
    v->first = (uintptr_t)frame->data[i] - base;
    v->prefix = v->suffix_at = ref->size;
    if (packet < base + ref->size && base < packet + readable) {
        v->prefix = packet > base ? packet - base : 0;
        v->suffix_at = FFMIN(ref->size, packet + readable - base);
    }
    return 0;
}

static int bmp_read_palette(AVCodecContext *ctx, AVFrame *frame, const AVPacket *pkt, const BMPHeader *h)
{
    BMPPlane v;
    uint64_t result;
    if (bmp_plane(frame, 1, pkt, &v) < 0 || v.first > v.ref->size || AVPALETTE_SIZE > v.ref->size - v.first ||
        (v.first + AVPALETTE_SIZE > v.prefix && v.first < v.suffix_at))
        return AVERROR_INVALIDDATA;
    if (!vive_bmp_decode_palette(pkt->data, pkt->size, v.ref->data + v.first, AVPALETTE_SIZE,
                                 h->info, h->offset, h->depth, HAVE_BIGENDIAN, &result))
        return AVERROR_INVALIDDATA;
    if (result & 1)
        av_log(ctx, AV_LOG_ERROR, "Incorrect number of colors - %X for bitdepth %u\n",
               AV_RL32(pkt->data + 46), (unsigned)h->depth);
    if (result & 2) {
        av_log(ctx, AV_LOG_ERROR, "palette doesn't fit in packet\n");
        return AVERROR_INVALIDDATA;
    }
    return 0;
}

static int bmp_read_rows(AVCodecContext *ctx, AVFrame *frame, const AVPacket *pkt, const BMPHeader *h, int stride)
{
    BMPPlane v;
    if (bmp_plane(frame, 0, pkt, &v) < 0 || !vive_bmp_decode_rows(pkt->data + h->offset, pkt->size - h->offset,
            v.ref->data, v.prefix, v.ref->data + v.suffix_at, v.ref->size - v.suffix_at, v.first,
            (int64_t)frame->linesize[0], v.suffix_at, ctx->width, ctx->height, h->height, h->depth, stride, HAVE_BIGENDIAN))
        return AVERROR_INVALIDDATA;
    return 0;
}

static int bmp_check_alpha(AVCodecContext *ctx, AVFrame *frame)
{
    AVBufferRef *ref = av_frame_get_plane_buffer(frame, 0);
    uint64_t found;
    if (!ref || !vive_bmp_alpha_present(ref->data, ref->size, (uintptr_t)frame->data[0] - (uintptr_t)ref->data,
                                        (int64_t)frame->linesize[0], ctx->width, ctx->height, &found))
        return AVERROR_INVALIDDATA;
    if (!found)
        ctx->pix_fmt = frame->format = AV_PIX_FMT_BGR0;
    return 0;
}

static int bmp_read_rle(AVCodecContext *ctx, AVFrame *frame, const AVPacket *pkt, const BMPHeader *h)
{
    BMPPlane v;
    uint64_t diag, consumed, column, line, run, first, pitch;
    size_t size = pkt->size - h->offset;
    if (bmp_plane(frame, 0, pkt, &v) < 0 || !vive_bmp_decode_rle(pkt->data + h->offset, size,
            v.ref->data, v.prefix, v.ref->data + v.suffix_at, v.ref->size - v.suffix_at,
            v.first, (int64_t)frame->linesize[0], v.suffix_at, ctx->width, ctx->height, h->height,
            h->comp, h->depth, HAVE_BIGENDIAN, &diag, &consumed, &column, &line, &run, &first, &pitch))
        return AVERROR_INVALIDDATA;
    /* The upstream BMP decoder publishes its partial picture on MS RLE errors. */
    switch (diag) {
    case 1: av_log(ctx, AV_LOG_ERROR, "MS RLE: bytestream overrun, %dx%d left\n", (int)(ctx->width - column), (int)line); break;
    case 2: av_log(ctx, AV_LOG_ERROR, "MS RLE: frame/stream ptr just went out of bounds (copy)\n"); break;
    case 3: av_log(ctx, AV_LOG_ERROR, "MS RLE: frame ptr just went out of bounds (run) %d %d %d\n", (int)column, (int)run, ctx->width); break;
    case 4: av_log(ctx, AV_LOG_ERROR, "MS RLE: ended frame decode with %d bytes left over\n", (int)(size - consumed)); break;
    case 5: av_log(ctx, AV_LOG_ERROR, "Next line is beyond picture bounds (%d bytes left)\n", (int)(size - consumed)); break;
    case 6: av_log(ctx, AV_LOG_ERROR, "Skip beyond picture bounds\n"); break;
    case 7: av_log(ctx, AV_LOG_ERROR, "bytestream overrun\n"); break;
    case 8: av_log(ctx, AV_LOG_WARNING, "MS RLE warning: no end-of-picture code\n"); break;
    case 9: av_log(ctx, AV_LOG_ERROR, "Unknown depth %d\n", (int)h->depth); break;
    }
    frame->data[0] = v.ref->data + first;
    frame->linesize[0] = (int64_t)pitch;
    return 0;
}

static int bmp_decode_frame(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *pkt)
{
    BMPHeader h;
    int stride, ret = bmp_prepare(ctx, pkt, &h, &stride);
    if (ret < 0 || (ret = ff_get_buffer(ctx, frame, 0)) < 0)
        return ret;
    int rle = h.comp == BMP_RLE4 || h.comp == BMP_RLE8;
    if (rle) {
        BMPPlane v;
        if (bmp_plane(frame, 0, pkt, &v) < 0 || !vive_bmp_blank_rows(v.ref->data, v.prefix,
                v.ref->data + v.suffix_at, v.ref->size - v.suffix_at, v.first,
                (int64_t)frame->linesize[0], v.suffix_at, ctx->height))
            return AVERROR_INVALIDDATA;
    }
    if (ctx->pix_fmt == AV_PIX_FMT_PAL8 && (ret = bmp_read_palette(ctx, frame, pkt, &h)) < 0)
        return ret;
    ret = rle ? bmp_read_rle(ctx, frame, pkt, &h) : bmp_read_rows(ctx, frame, pkt, &h, stride);
    if (ret < 0)
        return ret;
    if (ctx->pix_fmt == AV_PIX_FMT_BGRA && (ret = bmp_check_alpha(ctx, frame)) < 0)
        return ret;
    *got = 1;
    return pkt->size;
}
