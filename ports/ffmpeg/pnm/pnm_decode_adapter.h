/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "pnm_frame_adapter.h"
#include "decoder_planes.h"
#include "libavutil/pixdesc.h"

static int pnm_decode_frame(AVCodecContext *avctx, AVFrame *p, int *got_frame, AVPacket *pkt)
{
    PNMContext *s = avctx->priv_data;
    size_t available = ff_vive_packet_available(pkt);
    if (pkt->size < 0 || available < (size_t)pkt->size)
        return AVERROR_INVALIDDATA;
    s->bytestream = s->bytestream_start = pkt->data;
    s->bytestream_end = pkt->data + pkt->size;
    int ret = ff_pnm_decode_header(avctx, s);
    if (ret < 0)
        return ret;
    if (avctx->skip_frame >= AVDISCARD_ALL)
        return pkt->size;
    uint64_t used = s->bytestream - pkt->data, rows, minimum;
    const unsigned magic = s->type + '0';
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(avctx->pix_fmt);
    const unsigned channels = desc->nb_components;
    const unsigned bits = (desc->comp[0].depth + 7U) / 8U * 8U;
    const unsigned precision = desc->comp[0].depth == 1 ? 1 : bits;
    const unsigned yuv = avctx->codec_id == AV_CODEC_ID_PGMYUV && (magic == '2' || magic == '5');
    const int w = avctx->width, h = avctx->height;
    if ((uint64_t)w*h / 8 > pkt->size - used)
        return AVERROR_INVALIDDATA;
    ret = ff_get_buffer(avctx, p, 0);
    if (ret < 0)
        return ret;
    avctx->bits_per_raw_sample = av_log2(s->maxval) + 1;
    if (!vive_netpbm_image(magic, w, h, channels, precision, yuv, &rows, &minimum) ||
        minimum > pkt->size - used)
        return AVERROR_INVALIDDATA;
    uint64_t lo[3], stride[3], widths[3], heights[3], flip[3];
    size_t readable = ff_vive_decoder_packet_readable(pkt, available);
    for (int j = 0; j < 3; j++) {
        if (!vive_netpbm_plane(magic, w, h, channels, precision, yuv, j, &widths[j], &heights[j], &flip[j]))
            return AVERROR_INVALIDDATA;
        if (!heights[j])
            continue;
        if (ff_vive_bind_decoder_plane(p, j, pkt, readable, widths[j], heights[j],
                                      vive_netpbm_writable, &lo[j], &stride[j]) < 0)
            return AVERROR_INVALIDDATA;
        for (int k = 0; k < j; k++)
            if (!vive_netpbm_disjoint(lo[k], widths[k], heights[k], stride[k],
                                      lo[j], widths[j], heights[j], stride[j]))
                return AVERROR_INVALIDDATA;
    }
    const FFViveNetpbmFrame layout = { magic, w, h, channels, precision, yuv };
    for (uint64_t i = 0; i < rows; i++) {
        FFViveNetpbmRow row;
        uint64_t consumed;
        if (!ff_vive_netpbm_row(&layout, p, 0, i, &row) || used > pkt->size ||
            !vive_netpbm_decode_row(pkt->data + used, pkt->size - used, row.data[0], row.bytes[0],
                                    row.data[1], row.bytes[1], row.data[2], row.bytes[2], magic,
                                    row.width, channels, precision, (uint32_t)s->maxval, yuv,
                                    s->endian, av_float2int(s->scale), HAVE_FAST_FLOAT16, HAVE_BIGENDIAN, &consumed))
            return AVERROR_INVALIDDATA;
        used += consumed;
    }
    for (int j = 0; j < 3; j++) {
        if (flip[j]) {
            p->data[j] += (ptrdiff_t)(heights[j] - 1) * p->linesize[j];
            p->linesize[j] = -p->linesize[j];
        }
    }
    s->bytestream = pkt->data + used;
    *got_frame = 1;
    return used;
}
