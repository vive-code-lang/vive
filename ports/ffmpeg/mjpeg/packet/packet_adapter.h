/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mjpeg_packet.h"

typedef struct {
    MJpegDecodeContext *s;
    AVCodecContext *ctx;
    AVFrame *frame;
    int *got_frame;
    const uint8_t *buf;
} ViveJpegPacket;

static inline ViveJpegPacket *jpeg_packet(uint64_t job)
{
    return (ViveJpegPacket *)(uintptr_t)job;
}

bool ff_vive_packet_free_chunk(uint64_t context, uint64_t i)
{
    MJpegDecodeContext *s = (void *)(uintptr_t)context;
    av_freep(&s->iccentries[i].data);
    return true;
}

bool ff_vive_packet_clear_chunks(uint64_t context, uint64_t present)
{
    MJpegDecodeContext *s = (void *)(uintptr_t)context;
    if (present)
        av_freep(&s->iccentries);
    s->iccread = s->iccnum = 0;
    return true;
}

bool ff_vive_packet_reset_headers(uint64_t job, uint64_t size)
{
    MJpegDecodeContext *s = jpeg_packet(job)->s;
    s->force_pal8 = 0;
    s->buf_size = size;
    av_exif_free(&s->exif_metadata);
    av_freep(&s->stereo3d);
    s->adobe_transform = -1;
    return true;
}

bool ff_vive_packet_release_icc(uint64_t job)
{
    reset_icc_profile(jpeg_packet(job)->s);
    return true;
}

bool ff_vive_packet_report(uint64_t job, uint64_t kind, uint64_t a, uint64_t b)
{
    ViveJpegPacket *p = jpeg_packet(job);
    AVCodecContext *ctx = p->ctx;
    switch (kind) {
    case 0: ff_dlog(NULL, "find_marker skipped %td bytes\n", (ptrdiff_t)a - (b ? 2 : 0)); break;
    case 1: av_log(ctx, AV_LOG_ERROR, "MJPEG packet 0x%x too big (%td/%d), corrupt data?\n", (int)a, (ptrdiff_t)b, p->s->buf_size); break;
    case 2: av_log(ctx, AV_LOG_DEBUG, "marker=%x avail_size_in_buf=%td\n", (int)a, (ptrdiff_t)b); break;
    case 3: av_log(ctx, AV_LOG_DEBUG, "restart marker: %d\n", (int)a & 15); break;
    case 4: av_log(ctx, AV_LOG_ERROR, "unable to decode APP fields: %s\n", av_err2str((int)a)); break;
    case 5: av_log(ctx, AV_LOG_ERROR, "JPEG-LS support not enabled.\n"); break;
    case 6: av_log(ctx, AV_LOG_ERROR, "huffman table decode error\n"); break;
    case 7: av_log(ctx, AV_LOG_ERROR, "mjpeg: unsupported coding type (%x)\n", (int)a); break;
    case 8: av_log(ctx, AV_LOG_DEBUG, "marker parser used %d bytes\n", (int)a); break;
    case 9: av_log(ctx, AV_LOG_WARNING, "EOI missing, emulating\n"); break;
    case 10: av_log(ctx, AV_LOG_FATAL, "No JPEG data found in image\n"); break;
    case 11: av_log(ctx, AV_LOG_WARNING, "Found EOI before any SOF, ignoring\n"); break;
    case 12: av_log(ctx, AV_LOG_DEBUG, "decode frame unused %td bytes\n", (ptrdiff_t)a); break;
    }
    return true;
}

bool ff_vive_packet_bind_marker(uint64_t job, uint64_t offset, uint64_t size, uint64_t marker)
{
    ViveJpegPacket *p = jpeg_packet(job);
    bytestream2_init(&p->s->gB, p->buf + offset, size);
    if (p->ctx->debug & FF_DEBUG_STARTCODE)
        av_log(p->ctx, AV_LOG_DEBUG, "startcode: %X\n", (int)marker);
    return true;
}

bool ff_vive_packet_used(uint64_t job, uint64_t *count)
{
    *count = bytestream2_tell(&jpeg_packet(job)->s->gB);
    return true;
}

bool ff_vive_packet_skip_all(uint64_t job, uint64_t *flag)
{
    *flag = jpeg_packet(job)->ctx->skip_frame == AVDISCARD_ALL;
    return true;
}

bool ff_vive_packet_explode(uint64_t job, uint64_t *flag)
{
    *flag = jpeg_packet(job)->ctx->err_recognition & AV_EF_EXPLODE;
    return true;
}

bool ff_vive_packet_app(uint64_t job, uint64_t marker, uint64_t *code)
{
    *code = mjpeg_decode_app(jpeg_packet(job)->s, marker);
    return true;
}

#define VIVE_PACKET_READER(name, callback)                      \
bool ff_vive_packet_##name(uint64_t job, uint64_t *code)         \
{                                                               \
    *code = callback(jpeg_packet(job)->s);                       \
    return true;                                                 \
}
VIVE_PACKET_READER(comment, mjpeg_decode_com)
VIVE_PACKET_READER(quant, ff_mjpeg_decode_dqt)
VIVE_PACKET_READER(huffman, ff_mjpeg_decode_dht)
VIVE_PACKET_READER(restart, mjpeg_decode_dri)
#undef VIVE_PACKET_READER

bool ff_vive_packet_start_image(uint64_t job, uint64_t pos, uint64_t available)
{
    ViveJpegPacket *p = jpeg_packet(job);
    p->s->restart_interval = 0;
    p->s->raw_image_buffer = p->buf + pos;
    p->s->raw_image_buffer_size = available;
    return true;
}

bool ff_vive_packet_start_frame(uint64_t job, uint64_t marker, uint64_t lossless,
                                uint64_t jpeg_ls, uint64_t progressive, uint64_t *code)
{
    ViveJpegPacket *p = jpeg_packet(job);
    /* FFmpeg's MJPEG profile values are the SOF marker codes. */
    p->ctx->profile = marker;
#if FF_API_CODEC_PROPS
FF_DISABLE_DEPRECATION_WARNINGS
    if (lossless) p->ctx->properties |= FF_CODEC_PROPERTY_LOSSLESS;
FF_ENABLE_DEPRECATION_WARNINGS
#endif
    p->s->lossless = lossless;
    p->s->ls = jpeg_ls;
    p->s->progressive = progressive;
    *code = ff_mjpeg_decode_sof(p->s);
    return true;
}

bool ff_vive_packet_extension(uint64_t job, uint64_t *code)
{
#if CONFIG_JPEGLS_DECODER
    *code = ff_jpegls_decode_lse(jpeg_packet(job)->s);
#else
    *code = AVERROR(ENOSYS);
#endif
    return true;
}

bool ff_vive_packet_start_scan(uint64_t job, uint64_t *code)
{
    MJpegDecodeContext *s = jpeg_packet(job)->s;
    s->cur_scan++;
    *code = ff_mjpeg_decode_sos(s);
    return true;
}

bool ff_vive_packet_picture(uint64_t job, uint64_t *got, uint64_t *scans, uint64_t *progressive,
                            uint64_t *interlaced, uint64_t *bottom, uint64_t *polarity,
                            uint64_t *lossless, uint64_t *hardware)
{
    ViveJpegPacket *p = jpeg_packet(job);
    *got = p->s->got_picture;
    *scans = p->s->cur_scan;
    *progressive = p->s->progressive;
    *interlaced = p->s->interlaced;
    *bottom = p->s->bottom_field;
    *polarity = p->s->interlace_polarity;
    *lossless = p->s->lossless;
    *hardware = !!p->ctx->hwaccel;
    return true;
}

bool ff_vive_packet_reconstruct(uint64_t job)
{
    mjpeg_idct_scan_progressive_ac(jpeg_packet(job)->s);
    return true;
}

bool ff_vive_packet_reset_scans(uint64_t job)
{
    jpeg_packet(job)->s->cur_scan = 0;
    return true;
}

bool ff_vive_packet_set_bottom(uint64_t job, uint64_t field)
{
    jpeg_packet(job)->s->bottom_field = field;
    return true;
}

bool ff_vive_packet_finish_hw(uint64_t job, uint64_t *code)
{
    ViveJpegPacket *p = jpeg_packet(job);
    int ret = FF_HW_SIMPLE_CALL(p->ctx, end_frame);
    if (ret >= 0)
        av_freep(&p->s->hwaccel_picture_private);
    *code = ret;
    return true;
}

bool ff_vive_packet_ref_frame(uint64_t job, uint64_t *code)
{
    ViveJpegPacket *p = jpeg_packet(job);
    *code = av_frame_ref(p->frame, p->s->picture_ptr);
    return true;
}

bool ff_vive_packet_deliver(uint64_t job, uint64_t lossless)
{
    ViveJpegPacket *p = jpeg_packet(job);
    if (lossless)
        p->frame->flags |= AV_FRAME_FLAG_LOSSLESS;
    *p->got_frame = 1;
    p->s->got_picture = 0;
    if (!lossless && p->ctx->debug & FF_DEBUG_QP) {
        int *q = p->s->qscale;
        av_log(p->ctx, AV_LOG_DEBUG, "QP: %d\n", FFMAX3(q[0], q[1], q[2]));
    }
    return true;
}

bool ff_vive_packet_clear_picture(uint64_t job)
{
    jpeg_packet(job)->s->got_picture = 0;
    return true;
}
