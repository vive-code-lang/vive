/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Public packet API. A session can continue after a rejected packet. */
#include "libavcodec/avcodec.h"
#include "libavutil/imgutils.h"
#include "libavutil/intreadwrite.h"
#undef NDEBUG
#include <assert.h>
#include <stdio.h>

static void word(int value)
{
    uint8_t buf[4];
    AV_WL32(buf, value);
    assert(fwrite(buf, sizeof(buf), 1, stdout) == 1);
}

static int picture(const AVFrame *f)
{
    int size = av_image_get_buffer_size(f->format, f->width, f->height, 1);
    assert(size > 0);
    uint8_t *plane = av_malloc(size);
    assert(plane);
    assert(av_image_copy_to_buffer(plane, size, (const uint8_t *const *)f->data, f->linesize,
                                   f->format, f->width, f->height, 1) == size);
    word(f->format); word(f->width); word(f->height); word(f->flags);
    word(f->sample_aspect_ratio.num); word(f->sample_aspect_ratio.den); word(size);
    assert(fwrite(plane, size, 1, stdout) == 1);
    av_free(plane);
    return size;
}

int main(void)
{
    const AVCodec *codec = avcodec_find_decoder_by_name("jpeg2000");
    AVCodecContext *ctx = NULL;
    AVFrame *frame = av_frame_alloc();
    AVPacket *pkt = av_packet_alloc();
    unsigned pictures = 0, errors = 0, bytes = 0, inputs = 0;
    uint8_t head[5];
    assert(codec && frame && pkt);
    av_log_set_level(AV_LOG_QUIET);
    while (fread(head, sizeof(head), 1, stdin)) {
        int flags = head[0], size = AV_RL32(head + 1);
        if (flags & 1) {
            avcodec_free_context(&ctx);
            ctx = avcodec_alloc_context3(codec);
            assert(ctx);
            ctx->thread_count = 1;
            ctx->strict_std_compliance = flags & 2 ? FF_COMPLIANCE_STRICT : FF_COMPLIANCE_NORMAL;
            assert(!avcodec_open2(ctx, codec, NULL));
        }
        ctx->skip_frame = flags & 4 ? AVDISCARD_ALL : AVDISCARD_DEFAULT;
        assert(!av_new_packet(pkt, size));
        assert(fread(pkt->data, size, 1, stdin) == 1);
        int rc = avcodec_send_packet(ctx, pkt);
        av_packet_unref(pkt);
        word(rc);
        if (!rc) {
            while (!(rc = avcodec_receive_frame(ctx, frame))) {
                word(0);
                bytes += picture(frame);
                av_frame_unref(frame);
                pictures++;
            }
            word(rc);
        }
        errors += rc < 0 && rc != AVERROR(EAGAIN) && rc != AVERROR_EOF;
        word(ctx->profile); word(ctx->bits_per_raw_sample); word(ctx->pix_fmt);
        word(ctx->width); word(ctx->height); word(ctx->coded_width); word(ctx->coded_height);
        word(ctx->sample_aspect_ratio.num); word(ctx->sample_aspect_ratio.den);
        inputs++;
    }
    avcodec_free_context(&ctx);
    av_packet_free(&pkt);
    av_frame_free(&frame);
    assert(feof(stdin) && inputs && pictures && errors);
    fprintf(stderr, "packets=%u pictures=%u errors=%u pixel_bytes=%u\n", inputs, pictures, errors, bytes);
    return 0;
}
