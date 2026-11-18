/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "pnm_frame_adapter.h"
#include "encoder_planes.h"
#include "libavutil/imgutils.h"
#include "libavutil/pixdesc.h"
#if HAVE_FAST_FLOAT16
#include <fenv.h>
#endif

static int pnm_encode_frame(AVCodecContext *avctx, AVPacket *pkt,
                            const AVFrame *p, int *got_packet)
{
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(avctx->pix_fmt);
    const int w = avctx->width, h = avctx->height;
    const unsigned bits = desc->comp[0].depth, channels = desc->nb_components;
    const int yuv = avctx->codec_id == AV_CODEC_ID_PGMYUV;
    unsigned magic;
    switch (avctx->codec_id) {
    case AV_CODEC_ID_PBM:    magic = '4'; break;
    case AV_CODEC_ID_PGM:
    case AV_CODEC_ID_PGMYUV: magic = '5'; break;
    case AV_CODEC_ID_PPM:    magic = '6'; break;
    case AV_CODEC_ID_PAM:    magic = '7'; break;
    case AV_CODEC_ID_PFM:    magic = channels == 1 ? 'f' : 'F'; break;
    case AV_CODEC_ID_PHM:    magic = channels == 1 ? 'h' : 'H'; break;
    default: return AVERROR(EINVAL);
    }
    uint8_t header[200];
    char scale[sizeof(header)];
    int scale_size = 0;
    if (bits == 32) {
        /* libc supplies its locale's decimal separator and floating environment. */
        scale_size = snprintf(scale, sizeof(scale), "%f", desc->flags & AV_PIX_FMT_FLAG_BE ? 1. : -1.);
        if (scale_size < 0 || scale_size >= sizeof(scale))
            return AVERROR(EINVAL);
    }
    uint64_t used, rows, minimum;
    if (!vive_netpbm_put_header(header, sizeof(header), (const uint8_t *)scale, scale_size, magic,
                                w, h, channels, bits, yuv, &used) ||
        !vive_netpbm_image(magic, w, h, channels, bits, yuv, &rows, &minimum))
        return AVERROR(EINVAL);
    int size = av_image_get_buffer_size(avctx->pix_fmt, w, h, 1);
    if (size < 0)
        return size;
    size_t requested = magic == '7' ? (bits == 1 ? (size_t)w*h : minimum) + used : size + 200U;
    int ret = ff_get_encode_buffer(avctx, pkt, requested, 0);
    if (ret < 0)
        return ret;
    const size_t offset = (uintptr_t)pkt->data - (uintptr_t)pkt->buf->data;
    const size_t span = pkt->size + (size_t)AV_INPUT_BUFFER_PADDING_SIZE;
    if (offset > pkt->buf->size || span > pkt->buf->size - offset || (size_t)pkt->size < requested)
        return AVERROR(EINVAL);
    for (int j = 0; j < 3; j++) {
        uint64_t bytes, lines, flip;
        if (!vive_netpbm_plane(magic, w, h, channels, bits, yuv, j, &bytes, &lines, &flip) ||
            (lines && ff_vive_bind_encoder_plane(p, j, bytes, lines, pkt, span, vive_netpbm_readable) < 0))
            return AVERROR_INVALIDDATA;
    }
    unsigned rounding = 0;
#if HAVE_FAST_FLOAT16
    if (avctx->codec_id == AV_CODEC_ID_PHM) {
        switch (fegetround()) {
        case FE_DOWNWARD:   rounding = 2; break;
        case FE_UPWARD:     rounding = 3; break;
        case FE_TOWARDZERO: rounding = 4; break;
        default:            rounding = 1; break;
        }
    }
#endif
    memcpy(pkt->data, header, used);
    const FFViveNetpbmFrame layout = { magic, w, h, channels, bits, yuv };
    for (uint64_t i = 0; i < rows; i++) {
        FFViveNetpbmRow row;
        uint64_t flags;
        if (!ff_vive_netpbm_row(&layout, p, 1, i, &row) || row.wire > pkt->size - used ||
            !vive_netpbm_encode_row(row.data[0], row.bytes[0], row.data[1], row.bytes[1],
                                    row.data[2], row.bytes[2], pkt->data + used, row.wire,
                                    magic, row.width, bits, rounding, HAVE_BIGENDIAN, &flags))
            return AVERROR_INVALIDDATA;
#if HAVE_FAST_FLOAT16
        if (flags)
            feraiseexcept((flags & 1 ? FE_INEXACT : 0) | (flags & 2 ? FE_UNDERFLOW : 0) |
                          (flags & 4 ? FE_OVERFLOW : 0) | (flags & 8 ? FE_INVALID : 0));
#endif
        used += row.wire;
    }
    av_shrink_packet(pkt, used);
    *got_packet = 1;
    return 0;
}
