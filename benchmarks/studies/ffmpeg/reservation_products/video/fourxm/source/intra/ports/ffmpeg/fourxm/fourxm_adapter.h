/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef AVCODEC_FOURXM_ADAPTER_H
#define AVCODEC_FOURXM_ADAPTER_H

#include "fourxm_vive.h"
#include "decoder_planes.h"

static int fourxm_packet_header(FourXContext *f, const AVPacket *pkt, int *frame_4cc)
{
    uint64_t kind, chunk, fits;
    const size_t available = ff_vive_packet_available(pkt);
    if (!vive_fourxm_header(pkt->data, FFMIN(available, (size_t)pkt->size),
                            pkt->size, &kind, &chunk, &fits))
        return AVERROR_INVALIDDATA;
    if (!fits) {
        av_log(f->avctx, AV_LOG_ERROR, "size mismatch %d %"PRIu64"\n", pkt->size, chunk);
        return AVERROR_INVALIDDATA;
    }
    *frame_4cc = (int)kind;
    return 0;
}

static int fourxm_bind_output(const AVFrame *frame, const AVPacket *pkt, int width, int height)
{
    uint64_t low, step;
    const size_t readable = ff_vive_decoder_packet_readable(pkt, ff_vive_packet_available(pkt));
    return ff_vive_bind_decoder_plane(frame, 0, pkt, readable, (uint64_t)width * 2, height,
                                      vive_fourxm_output_plane, &low, &step);
}

static int fourxm_predict_block(FourXContext *f, uint16_t *dst, const uint16_t *src,
                                int motion, int log2w, int rows, int stride,
                                int scale, unsigned dc)
{
    const size_t bytes = (size_t)stride * f->avctx->height * sizeof(*dst);
    if (!vive_fourxm_predict((const uint8_t *)f->last_frame_buffer, bytes,
                             (uint8_t *)f->frame_buffer, bytes,
                             src - f->last_frame_buffer, dst - f->frame_buffer,
                             (uint64_t)(int64_t)motion, log2w, rows, stride,
                             scale, dc, HAVE_BIGENDIAN)) {
        av_log(f->avctx, AV_LOG_ERROR, "mv out of pic\n");
        return AVERROR_INVALIDDATA;
    }
    return 0;
}

static int decode_i2_frame(FourXContext *f, const uint8_t *buf, int length)
{
    const int width = f->avctx->width, height = f->avctx->height;
    const size_t bytes = (size_t)width * height * sizeof(*f->frame_buffer);
    uint64_t next = 0, warnings, done;
    do {
        if (!vive_fourxm_intra_frame(buf, length, (uint8_t *)f->frame_buffer, bytes,
                                    width, height, next, HAVE_BIGENDIAN, &next,
                                    &warnings, &done)) {
            av_log(f->avctx, AV_LOG_ERROR, "packet size too small\n");
            return AVERROR_INVALIDDATA;
        }
        if (warnings & 1)
            av_log(f->avctx, AV_LOG_ERROR, "unk bit 1\n");
        if (warnings & 2)
            av_log(f->avctx, AV_LOG_ERROR, "unk bit 2\n");
    } while (!done);
    return 0;
}

#endif
