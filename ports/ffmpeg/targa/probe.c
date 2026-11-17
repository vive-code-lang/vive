/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Drive public libavcodec send/receive and return complete packets or active planes.
 * The allocator sentinel makes partial palettes and short literals observable. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libavcodec/avcodec.h"
#include "libavutil/error.h"
#include "libavutil/bprint.h"
#include "libavutil/imgutils.h"
#include "libavutil/opt.h"
#include "libavutil/pixdesc.h"

enum { TGA, Y216, ENCODE };
typedef struct { uint32_t mode, bits, width, height, flags, length; } Case;
typedef struct { int32_t status, format, width, height, pict, coded, raw, logs, length; } Result;

static AVBPrint messages;
static void capture(void *ctx, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_WARNING)
        av_vbprintf(&messages, fmt, args);
}

static void die(const char *why)
{
    fprintf(stderr, "%s\n", why);
    exit(1);
}
static void write_all(const void *ptr, size_t size)
{
    if (size && fwrite(ptr, 1, size, stdout) != size)
        die("write failed");
}

static int initialized_buffer(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    int ret = avcodec_default_get_buffer2(ctx, frame, flags);
    if (ret < 0)
        return ret;
    for (unsigned p = 0; p < AV_NUM_DATA_POINTERS; p++)
        if (frame->buf[p])
            memset(frame->buf[p]->data, 0xa5, frame->buf[p]->size);
    if (*(int *)ctx->opaque & 1) {
        int planes = av_pix_fmt_count_planes(frame->format);
        for (int p = 0; p < planes; p++) {
            frame->data[p] += (frame->height - 1) * frame->linesize[p];
            frame->linesize[p] = -frame->linesize[p];
        }
    }
    return 0;
}

static enum AVPixelFormat pixfmt(uint32_t bits)
{
    switch (bits) {
    case 8: return AV_PIX_FMT_PAL8;
    case 16: return AV_PIX_FMT_RGB555LE;
    case 24: return AV_PIX_FMT_BGR24;
    case 32: return AV_PIX_FMT_BGRA;
    case 40: return AV_PIX_FMT_GRAY8;
    default: die("unexpected input format"); return AV_PIX_FMT_NONE;
    }
}

static int rows(const AVFrame *frame, int plane)
{
    return frame->format == AV_PIX_FMT_PAL8 && plane == 1 ? 1 : frame->height;
}
static int width(const AVFrame *frame, int plane)
{
    return frame->format == AV_PIX_FMT_PAL8 && plane == 1 ? AVPALETTE_SIZE :
           av_image_get_linesize(frame->format, frame->width, plane);
}
static int planes(const AVFrame *frame)
{
    return frame->format == AV_PIX_FMT_PAL8 ? 2 : av_pix_fmt_count_planes(frame->format);
}
static int fill(AVFrame *f, const uint8_t *src, size_t length, int negative)
{
    int ret = av_frame_get_buffer(f, 32);
    if (ret < 0)
        return ret;
    for (int p = 0; p < planes(f); p++) {
        const int bytes = width(f, p), count = rows(f, p);
        for (int y = 0; y < count; y++) {
            if (length < bytes)
                die("short encoder fixture");
            memcpy(f->data[p] + y * f->linesize[p], src, bytes);
            src += bytes;
            length -= bytes;
        }
    }
    if (length)
        die("extra encoder fixture bytes");
    if (negative) {
        f->data[0] += (f->height - 1) * f->linesize[0];
        f->linesize[0] = -f->linesize[0];
    }
    return 0;
}

static void run(Case c, const uint8_t *src)
{
    const AVCodec *codec = c.mode == ENCODE ? avcodec_find_encoder(AV_CODEC_ID_TARGA) :
             avcodec_find_decoder(c.mode == TGA ? AV_CODEC_ID_TARGA : AV_CODEC_ID_TARGA_Y216);
    if (!codec)
        die("requested registered codec is absent");
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *f = av_frame_alloc();
    AVPacket *pkt = av_packet_alloc();
    if (!ctx || !f || !pkt)
        die("allocation failed");
    ctx->thread_count = 1;
    ctx->width = c.width;
    ctx->height = c.height;
    int flags = c.flags;
    ctx->opaque = &flags;
    if (c.mode == ENCODE) {
        ctx->time_base = (AVRational){1,25};
        ctx->pix_fmt = f->format = pixfmt(c.bits);
        f->width = c.width;
        f->height = c.height;
        if (av_opt_set_int(ctx->priv_data, "rle", !!(flags & 2), 0) < 0)
            die("encoder has no RLE option");
    } else {
        ctx->get_buffer2 = initialized_buffer;
    }
    int ret = avcodec_open2(ctx, codec, NULL);
    if (ret >= 0 && c.mode == ENCODE) {
        ret = fill(f, src, c.length, flags & 1);
        if (ret >= 0) ret = avcodec_send_frame(ctx, f);
        if (ret >= 0) ret = avcodec_receive_packet(ctx, pkt);
    } else if (ret >= 0) {
        if (av_new_packet(pkt, c.length) < 0) die("packet allocation failed");
        memcpy(pkt->data, src, c.length);
        ret = avcodec_send_packet(ctx, pkt);
        if (ret >= 0) ret = avcodec_receive_frame(ctx, f);
    }
    Result result = { ret, ctx->pix_fmt, ctx->width, ctx->height,
                      ret >= 0 ? f->pict_type : 0, ctx->bits_per_coded_sample, ctx->bits_per_raw_sample, messages.len, 0 };
    if (ret >= 0 && c.mode == ENCODE)
        result.length = pkt->size;
    else if (ret >= 0)
        for (int p = 0; p < planes(f); p++) result.length += rows(f, p) * width(f, p);
    write_all(&result, sizeof(result));
    write_all(messages.str, messages.len);
    if (ret >= 0 && c.mode == ENCODE) write_all(pkt->data, pkt->size);
    else if (ret >= 0) {
        for (int p = 0; p < planes(f); p++)
            for (int y = 0; y < rows(f, p); y++)
                write_all(f->data[p] + (ptrdiff_t)y * f->linesize[p], width(f, p));
    }
    av_frame_free(&f);
    av_packet_free(&pkt);
    avcodec_free_context(&ctx);
}

int main(void)
{
    Case c;
    av_bprint_init(&messages, 0, AV_BPRINT_SIZE_UNLIMITED);
    av_log_set_callback(capture);
    while (fread(&c, sizeof(c), 1, stdin)) {
        uint8_t *src = malloc(c.length ? c.length : 1);
        if (!src || (c.length && fread(src, 1, c.length, stdin) != c.length))
            die("invalid fixture");
        av_bprint_clear(&messages);
        run(c, src);
        free(src);
    }
    av_bprint_finalize(&messages, NULL);
    return ferror(stdin) || ferror(stdout);
}
