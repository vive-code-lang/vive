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

static int fourxm_literal_block(FourXContext *f, uint16_t *dst, int logw, int stride)
{
    const size_t bytes = (size_t)stride * f->avctx->height * sizeof(*dst);
    uint64_t consumed;

    if (!vive_fourxm_literal_pair(f->g2.buffer, bytestream2_get_bytes_left(&f->g2),
                                  (uint8_t *)f->frame_buffer, bytes, dst - f->frame_buffer,
                                  logw, stride, HAVE_BIGENDIAN, &consumed)) {
        av_log(f->avctx, AV_LOG_ERROR, "wordstream overread\n");
        return AVERROR_INVALIDDATA;
    }
    bytestream2_skipu(&f->g2, consumed);
    return 0;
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

enum FourXCommandAction {
    FOURXM_PREDICT, FOURXM_SKIP, FOURXM_SHORT_CODE, FOURXM_SHORT_DC,
};

static int fourxm_command_block(FourXContext *f, uint16_t *dst, const uint16_t *src,
                                int tag, int logw, int rows, int stride)
{
    uint64_t used, word_used, motion, scale, dc, action;

    if (!vive_fourxm_p_command(f->g.buffer, bytestream2_get_bytes_left(&f->g),
                               f->g2.buffer, bytestream2_get_bytes_left(&f->g2),
                               (const uint8_t *)f->mv, sizeof(f->mv),
                               f->version, tag, HAVE_BIGENDIAN,
                               &used, &word_used, &motion, &scale, &dc, &action))
        return AVERROR_INVALIDDATA;
    bytestream2_skipu(&f->g, used);
    bytestream2_skipu(&f->g2, word_used);
    if (action == FOURXM_SKIP)
        return 0;
    if (action == FOURXM_SHORT_CODE || action == FOURXM_SHORT_DC) {
        av_log(f->avctx, AV_LOG_ERROR, "%s overread\n",
               action == FOURXM_SHORT_CODE ? "bytestream" : "wordstream");
        return AVERROR_INVALIDDATA;
    }
    return fourxm_predict_block(f, dst, src, (int32_t)motion, logw, rows, stride, scale, dc);
}


static int fourxm_tree_block(FourXContext *f, uint16_t *dst, const uint16_t *src,
                             int logw, int logh, int stride, int index)
{
    uint64_t child_w, child_h, table, second, code, bits;
    int ret;

    if (get_bits_left(&f->gb) < 1)
        return AVERROR_INVALIDDATA;
    if (!vive_fourxm_p_code(f->version, index, show_bits(&f->gb, BLOCK_TYPE_VLC_BITS), &code, &bits))
        return AVERROR_INVALIDDATA;
    skip_bits(&f->gb, bits);
    if (!vive_fourxm_p_split(code, logw, logh, stride, &child_w, &child_h, &table, &second))
        return AVERROR_INVALIDDATA;
    if (table < BLOCK_TYPE_VLC_CLASSES) {
        ret = fourxm_tree_block(f, dst, src, child_w, child_h, stride, table);
        if (ret < 0)
            return ret;
        return fourxm_tree_block(f, dst + second, src + second, child_w, child_h, stride, table);
    }
    if (code == 6)
        return fourxm_literal_block(f, dst, logw, stride);
    return fourxm_command_block(f, dst, src, code, logw, 1 << logh, stride);
}

static int decode_p_block(FourXContext *f, uint16_t *dst, const uint16_t *src,
                          int logw, int logh, int stride)
{
    /* Every top-level block is 8 x 8 and starts in VLC table zero. */
    return fourxm_tree_block(f, dst, src, logw, logh, stride, 0);
}

static int fourxm_read_p_streams(FourXContext *f, const uint8_t *body, int length,
                                 const uint8_t *packet_sizes, unsigned *extra,
                                 unsigned *bit_size, unsigned *word_offset,
                                 unsigned *byte_offset)
{
    uint64_t start, bits, words, bytes, word_start, byte_start, fits;
    if (!vive_fourxm_p_streams(body, length, packet_sizes, 4, f->version,
                               &start, &bits, &words, &bytes,
                               &word_start, &byte_start, &fits))
        return AVERROR_INVALIDDATA;
    if (!fits) {
        av_log(f->avctx, AV_LOG_ERROR, "lengths %d %d %d %d\n",
               (int32_t)bits, (int32_t)bytes, (int32_t)words,
               (int32_t)(bits + bytes + words - length));
        return AVERROR_INVALIDDATA;
    }
    *extra       = start;
    *bit_size    = bits;
    *word_offset = word_start;
    *byte_offset = byte_start;
    return 0;
}

enum FourXFragmentAction {
    FOURXM_PENDING, FOURXM_COMPLETE, FOURXM_COMPLETE_MISMATCH,
    FOURXM_BAD_VERSION, FOURXM_BAD_SIZE, FOURXM_NO_SLOT, FOURXM_NO_ROOM,
};

static int fourxm_collect_fragment(FourXContext *f, const AVPacket *packet,
                                  const uint8_t **body, int *length, int *complete)
{
    uint64_t id, slot, total, stale[2], action;
    CFrameBuffer *cfrm;

    if (!vive_fourxm_fragment(packet->data, packet->size,
                              (const uint8_t *)f->cfrm, sizeof(f->cfrm),
                              CFRAME_BUFFER_COUNT, sizeof(CFrameBuffer),
                              offsetof(CFrameBuffer, id), offsetof(CFrameBuffer, size),
                              HAVE_BIGENDIAN, f->version, f->avctx->frame_num,
                              AV_INPUT_BUFFER_PADDING_SIZE, &id, &slot, &total,
                              &stale[0], &stale[1], &action))
        return AVERROR_INVALIDDATA;
    if (action == FOURXM_BAD_VERSION) {
        av_log(f->avctx, AV_LOG_ERROR, "cfrm in version %d\n", f->version);
        return AVERROR_INVALIDDATA;
    }
    if (action == FOURXM_BAD_SIZE) {
        av_log(f->avctx, AV_LOG_ERROR, "sizes invalid\n");
        return AVERROR_INVALIDDATA;
    }
    for (int i = 0; i < CFRAME_BUFFER_COUNT; i++)
        if ((stale[i >> 6] >> (i & 63)) & 1)
            av_log(f->avctx, AV_LOG_ERROR, "lost c frame %d\n", f->cfrm[i].id);
    if (action == FOURXM_NO_SLOT)
        return AVERROR_INVALIDDATA;
    cfrm = &f->cfrm[slot];
    cfrm->id = (int32_t)id;
    if (action == FOURXM_NO_ROOM)
        return AVERROR_INVALIDDATA;
    cfrm->data = av_fast_realloc(cfrm->data, &cfrm->allocated_size,
                                 total + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!cfrm->data) {
        av_log(f->avctx, AV_LOG_ERROR, "realloc failure\n");
        return AVERROR(ENOMEM);
    }
    memcpy(cfrm->data + cfrm->size, packet->data + 20, packet->size - 20);
    cfrm->size = total;
    *complete = action != FOURXM_PENDING;
    if (*complete) {
        *body = cfrm->data;
        *length = cfrm->size;
        if (action == FOURXM_COMPLETE_MISMATCH)
            av_log(f->avctx, AV_LOG_ERROR, "cframe id mismatch %d %"PRId64"\n",
                   cfrm->id, f->avctx->frame_num);
        cfrm->size = cfrm->id = 0;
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
