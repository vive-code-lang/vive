/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/buffer.h"
#include "bmp_adapter.h"

/* Portable tags for FFmpeg's native-endian pixel format aliases. */
static unsigned bmp_format_tag(enum AVPixelFormat fmt)
{
    switch (fmt) {
    case AV_PIX_FMT_BGRA:      return 0;
    case AV_PIX_FMT_BGR24:     return 1;
    case AV_PIX_FMT_RGB565:    return 2;
    case AV_PIX_FMT_RGB555:    return 3;
    case AV_PIX_FMT_RGB444:    return 4;
    case AV_PIX_FMT_RGB8:      return 5;
    case AV_PIX_FMT_BGR8:      return 6;
    case AV_PIX_FMT_RGB4_BYTE: return 7;
    case AV_PIX_FMT_BGR4_BYTE: return 8;
    case AV_PIX_FMT_GRAY8:     return 9;
    case AV_PIX_FMT_PAL8:      return 10;
    case AV_PIX_FMT_MONOBLACK: return 11;
    default:                   return UINT_MAX;
    }
}

static av_cold int bmp_encode_init(AVCodecContext *avctx)
{
    uint64_t depth;
    if (!vive_bmp_encode_depth(bmp_format_tag(avctx->pix_fmt), &depth))
        return AVERROR(EINVAL);
    avctx->bits_per_coded_sample = depth;
    return 0;
}

static int bmp_encode_frame(AVCodecContext *avctx, AVPacket *pkt,
                            const AVFrame *p, int *got_packet)
{
    unsigned tag = bmp_format_tag(avctx->pix_fmt);
    uint64_t row, stride, header, total;
    AVBufferRef *plane = av_frame_get_plane_buffer(p, 0);
    const uint8_t *palette = NULL;
    size_t palette_size = 0;
    int ret;
    if (!plane || !vive_bmp_encode_layout(tag, avctx->width, avctx->height,
                                         &row, &stride, &header, &total))
        return AVERROR(EINVAL);
    if ((ret = ff_get_encode_buffer(avctx, pkt, total, 0)) < 0)
        return ret;
    uintptr_t packet = (uintptr_t)pkt->data, base = (uintptr_t)plane->data;
    size_t offset = packet - (uintptr_t)pkt->buf->data;
    if (offset > pkt->buf->size || total > pkt->buf->size - offset || total > pkt->size)
        return AVERROR(EINVAL);
    uintptr_t packet_end = packet + pkt->size + AV_INPUT_BUFFER_PADDING_SIZE;
    if (avctx->pix_fmt == AV_PIX_FMT_PAL8) {
        AVBufferRef *pal = av_frame_get_plane_buffer(p, 1);
        uintptr_t address = (uintptr_t)p->data[1];
        if (!pal || (offset = address - (uintptr_t)pal->data) > pal->size ||
            AVPALETTE_SIZE > pal->size - offset ||
            (packet < address + AVPALETTE_SIZE && address < packet_end))
            return AVERROR_INVALIDDATA;
        palette = p->data[1];
        palette_size = AVPALETTE_SIZE;
    }

    /* The packet may lie in an unused stride gap in the same allocation.
     * Never borrow its bytes through the read-only input plane. */
    size_t prefix = plane->size, suffix_at = plane->size;
    if (packet < base + plane->size && base < packet_end) {
        prefix = packet > base ? packet - base : 0;
        suffix_at = FFMIN(plane->size, packet_end - base);
    }
    uint64_t first = (uintptr_t)p->data[0] - base;
    if (!vive_bmp_encode_rows(plane->data, prefix, plane->data + suffix_at, plane->size - suffix_at,
                              pkt->data + header, total - header, first, (int64_t)p->linesize[0], suffix_at,
                              row, stride, avctx->height, HAVE_BIGENDIAN && avctx->bits_per_coded_sample == 16) ||
        !vive_bmp_encode_header(pkt->data, header, tag, avctx->width, avctx->height, header, total) ||
        !vive_bmp_encode_palette(palette, palette_size, pkt->data, header, tag, HAVE_BIGENDIAN))
        return AVERROR_INVALIDDATA;
    *got_packet = 1;
    return 0;
}
