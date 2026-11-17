/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/hwaccel_internal.h"
#include "libavcodec/mjpegdec.h"
#include "libavutil/avassert.h"
#include "libavutil/mem.h"

static unsigned pictures, discarded, failures, hw_calls;
static int hw_answer;

static void record(void *ctx, int level, const char *fmt, va_list args)
{
    static const char *const tags[] = { "marker=", "startcode:", "restart marker:",
        "unable to decode APP", "JPEG-LS support", "huffman table decode",
        "mjpeg: unsupported coding", "marker parser used", "EOI missing", "No JPEG data",
        "Found EOI", "decode frame unused", "QP:" };
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(tags); i++)
        if (!strncmp(fmt, tags[i], strlen(tags[i]))) {
            vprintf(fmt, args);
            return;
        }
}

static AVCodecContext *open_mjpeg(void)
{
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_MJPEG);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    ctx->thread_count = 1;
    ctx->debug = FF_DEBUG_STARTCODE | FF_DEBUG_QP;
    av_assert0(avcodec_open2(ctx, codec, NULL) == 0);
    return ctx;
}

static long offset(const uint8_t *p, const AVPacket *pkt)
{
    uintptr_t n = (uintptr_t)p - (uintptr_t)pkt->data;
    return n <= (unsigned)pkt->size ? (long)n : -1;
}

static void run(AVCodecContext *ctx, AVPacket *pkt, unsigned id)
{
    MJpegDecodeContext *s = ctx->priv_data;
    AVFrame *f = av_frame_alloc();
    int got = 0;
    int rc = ff_mjpeg_decode_frame_from_buf(ctx, f, &got, pkt, pkt->data, pkt->size);
    printf("packet %u %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %ld %ld %zu %d\n",
           id, rc, got, ctx->profile, s->force_pal8, s->ls, s->lossless, s->progressive,
           s->got_picture, s->cur_scan, s->bottom_field, s->restart_interval, f->width, f->height,
           f->format, f->flags, offset(s->gB.buffer, pkt), offset(s->raw_image_buffer, pkt),
           s->raw_image_buffer_size, !!s->hwaccel_picture_private);
    pictures += got != 0;
    discarded += !got && rc >= 0;
    failures += rc < 0;
    av_frame_free(&f);
}

static int end_frame(AVCodecContext *ctx)
{
    hw_calls++;
    return hw_answer;
}

static void field_cases(void)
{
    const FFHWAccel hw = { .end_frame = end_frame };
    for (unsigned id = 0; id < 128; id++) {
        AVCodecContext *ctx = open_mjpeg();
        MJpegDecodeContext *s = ctx->priv_data;
        AVPacket *pkt = av_packet_alloc();
        av_assert0(av_new_packet(pkt, 2) == 0);
        pkt->data[0] = 0xff;
        pkt->data[1] = (id & 1) ? 0xd9 : 0;
        s->picture_ptr = s->picture;
        s->picture->format = ctx->pix_fmt = AV_PIX_FMT_GRAY8;
        s->picture->width = s->width = 8;
        s->picture->height = s->height = 8;
        av_assert0(av_frame_get_buffer(s->picture, 16) == 0);
        s->nb_components = 1;
        s->interlaced = !!(id & 2);
        s->bottom_field = !!(id & 4);
        s->interlace_polarity = !!(id & 8);
        s->got_picture = 1;
        s->cur_scan = !!(id & 16);
        s->lossless = id % 3 == 1;
        hw_answer = id & 32 ? AVERROR(EINVAL) : 0;
        if (id & 64) {
            ctx->hwaccel = &hw.p;
            s->hwaccel_picture_private = av_malloc(8);
        }
        run(ctx, pkt, id);
        ctx->hwaccel = NULL;
        av_freep(&s->hwaccel_picture_private);
        av_packet_free(&pkt);
        avcodec_free_context(&ctx);
    }
}

static void media(const char *path)
{
    static const uint8_t prefixes[][10] = {
        {0}, {2,255,217}, {6,23,255,0,255,1,88}, {6,255,208,255,215,255,211},
        {4,255,254,0,1}, {4,255,224,0,1}, {4,255,196,0,1},
        {6,255,221,0,4,0,19}, {4,255,221,0,2}, {6,255,197,255,204,255,207},
        {6,255,218,0,4,1,2}, {4,255,219,0,1}, {4,255,248,0,1},
        {8,255,254,0,6,'A','V','I','D'},
    };
    FILE *in = fopen(path, "rb");
    av_assert0(in && fseek(in, 0, SEEK_END) == 0);
    size_t length = ftell(in);
    rewind(in);
    uint8_t *original = av_malloc(length);
    av_assert0(fread(original, 1, length, in) == length);
    fclose(in);
    for (unsigned series = 0; series < 8; series++) {
        AVCodecContext *ctx = open_mjpeg();
        AVPacket *packets[FF_ARRAY_ELEMS(prefixes)];
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(prefixes); i++) {
            unsigned id = series * FF_ARRAY_ELEMS(prefixes) + i;
            const uint8_t *prefix = prefixes[(i + series) % FF_ARRAY_ELEMS(prefixes)];
            size_t keep = length, n = prefix[0];
            if (series == 1 || series == 5) keep = length > 2 ? length - 2 : 0;
            if (series == 2 || series == 6) keep = length * i / FF_ARRAY_ELEMS(prefixes);
            AVPacket *pkt = packets[i] = av_packet_alloc();
            av_assert0(av_new_packet(pkt, n + keep + 3) == 0);
            memcpy(pkt->data, prefix + 1, n);
            memcpy(pkt->data + n, original, keep);
            memset(pkt->data + n + keep, 0x71, 3);
            ctx->skip_frame = (series == 3 || series == 6) ? AVDISCARD_ALL : AVDISCARD_DEFAULT;
            ctx->err_recognition = (series & 4) ? AV_EF_EXPLODE : 0;
            run(ctx, pkt, id);
        }
        avcodec_free_context(&ctx);
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(packets); i++)
            av_packet_free(&packets[i]);
    }
    av_free(original);
}

int main(int argc, char **argv)
{
    av_log_set_callback(record);
    field_cases();
    for (int i = 1; i < argc; i++) media(argv[i]);
    av_assert0(hw_calls && failures && pictures && discarded);
    fprintf(stderr, "%u delivered, %u no-picture returns, %u refusals, %u hardware end calls\n",
            pictures, discarded, failures, hw_calls);
    return 0;
}
