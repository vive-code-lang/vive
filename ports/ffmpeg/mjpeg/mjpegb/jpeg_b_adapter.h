/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "jpeg_b_vive.h"

typedef struct ViveMJPEGBPacket {
    AVCodecContext *ctx;
    MJpegDecodeContext *s;
    AVFrame *out;
    int *got_frame;
    const uint8_t *bytes;
} ViveMJPEGBPacket;

static ViveMJPEGBPacket *mjpb(uint64_t job)
{
    return (void *)(uintptr_t)job;
}

bool ff_vive_mjpb_begin(uint64_t job, uint64_t size, uint64_t got, uint64_t adobe)
{
    MJpegDecodeContext *s = mjpb(job)->s;
    s->got_picture = got;
    s->adobe_transform = (int32_t)adobe;
    s->buf_size = size;
    return true;
}

bool ff_vive_mjpb_field(uint64_t job, uint64_t at, uint64_t n,
                        uint64_t restart, uint64_t skip, uint64_t *status)
{
    ViveMJPEGBPacket *p = mjpb(job);
    GetBitContext reader;
    p->s->restart_interval = restart;
    p->s->mjpb_skiptosod = skip;
    *status = (int64_t)init_get_bits8(&reader, at ? p->bytes + at : p->bytes, n);
    return true;
}

bool ff_vive_mjpb_bad_tag(uint64_t job)
{
    av_log(mjpb(job)->ctx, AV_LOG_WARNING, "not mjpeg-b (bad fourcc)\n");
    return true;
}

bool ff_vive_mjpb_field_size(uint64_t job, uint64_t size)
{
    av_log(mjpb(job)->ctx, AV_LOG_DEBUG, "field size: 0x%"PRIx32"\n", (uint32_t)size);
    return true;
}

bool ff_vive_mjpb_offset(uint64_t job, uint64_t id, uint64_t raw, uint64_t size,
                         uint64_t value, uint64_t invalid)
{
    static const char *const display[] = {"second field", "dqt", "dht", "sof", "sos", "sod"};
    static const char *const warnings[] = {"second_field_offs", "dqt", "dht", "sof", "sos", "sof"};
    AVCodecContext *ctx = mjpb(job)->ctx;
    if (invalid)
        av_log(ctx, AV_LOG_WARNING, "%s is %d and size is %d\n", warnings[id], (int32_t)raw, (int)size);
    av_log(ctx, AV_LOG_DEBUG, "%s offs: 0x%"PRIx32"\n", display[id], (uint32_t)value);
    return true;
}

bool ff_vive_mjpb_bind(uint64_t job, uint64_t at, uint64_t length)
{
    ViveMJPEGBPacket *p = mjpb(job);
    bytestream2_init(&p->s->gB, p->bytes + at, length);
    return true;
}

bool ff_vive_mjpb_marker(uint64_t job, uint64_t id, uint64_t *status)
{
    static int (*const handlers[])(MJpegDecodeContext *) = {
        NULL, ff_mjpeg_decode_dqt, ff_mjpeg_decode_dht, ff_mjpeg_decode_sof, ff_mjpeg_decode_sos
    };
    *status = (int64_t)handlers[id](mjpb(job)->s);
    return true;
}

bool ff_vive_mjpb_flags(uint64_t job, uint64_t *mode)
{
    AVCodecContext *ctx = mjpb(job)->ctx;
    *mode = !!(ctx->err_recognition & AV_EF_EXPLODE) | ((ctx->skip_frame == AVDISCARD_ALL) << 1) |
            (!!(ctx->debug & FF_DEBUG_QP) << 2);
    return true;
}

bool ff_vive_mjpb_set_skip(uint64_t job, uint64_t bytes)
{
    mjpb(job)->s->mjpb_skiptosod = (int32_t)bytes;
    return true;
}

bool ff_vive_mjpb_drain(uint64_t job)
{
    GetByteContext *gb = &mjpb(job)->s->gB;
    bytestream2_skipu(gb, bytestream2_get_bytes_left(gb));
    return true;
}

bool ff_vive_mjpb_picture(uint64_t job, uint64_t *interlaced, uint64_t *bottom,
                          uint64_t *polarity, uint64_t *got, uint64_t *lossless)
{
    MJpegDecodeContext *s = mjpb(job)->s;
    *interlaced = s->interlaced; *bottom = s->bottom_field; *polarity = s->interlace_polarity;
    *got = s->got_picture; *lossless = s->lossless;
    return true;
}

bool ff_vive_mjpb_bottom(uint64_t job, uint64_t bottom)
{
    mjpb(job)->s->bottom_field = bottom;
    return true;
}

bool ff_vive_mjpb_no_picture(uint64_t job)
{
    av_log(mjpb(job)->ctx, AV_LOG_WARNING, "no picture\n");
    return true;
}

bool ff_vive_mjpb_move(uint64_t job)
{
    ViveMJPEGBPacket *p = mjpb(job);
    av_frame_move_ref(p->out, p->s->picture_ptr);
    p->s->got_picture = 0;
    return true;
}

bool ff_vive_mjpb_deliver(uint64_t job)
{
    *mjpb(job)->got_frame = 1;
    return true;
}

bool ff_vive_mjpb_qscale(uint64_t job, uint64_t *a, uint64_t *b, uint64_t *c)
{
    const int *q = mjpb(job)->s->qscale;
    *a = q[0]; *b = q[1]; *c = q[2];
    return true;
}

bool ff_vive_mjpb_note_qp(uint64_t job, uint64_t qp)
{
    av_log(mjpb(job)->ctx, AV_LOG_DEBUG, "QP: %d\n", (int)qp);
    return true;
}

static int mjpegb_decode_frame(AVCodecContext *ctx, AVFrame *out, int *got, AVPacket *pkt)
{
    ViveMJPEGBPacket job = { ctx, ctx->priv_data, out, got, pkt->data };
    uint64_t status;
    return vive_mjpegb_frame(pkt->data, pkt->size, (uintptr_t)&job, (int64_t)AVERROR_INVALIDDATA, &status)
         ? (int)status : AVERROR_INVALIDDATA;
}
