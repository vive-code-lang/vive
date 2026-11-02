/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"
#include "libavutil/intreadwrite.h"

static int step, input_new, input_free, frame_new, frame_free;
static const char *fault;
static const AVPacket *borrowed;
static int failing(const char *mode) { return step == 0 && fault && !strcmp(fault, mode); }

static void on_input(void *opaque, uint8_t *data)
{
    AVBufferRef *owner = opaque;
    av_buffer_unref(&owner);
    input_free++;
}

static void on_frame(void *opaque, uint8_t *data)
{
    AVBufferRef *owner = opaque;
    av_buffer_unref(&owner);
    frame_free++;
}

static int get_frame(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    if (failing("before")) return AVERROR(ENOMEM);
    int rc = avcodec_default_get_buffer2(ctx, frame, flags);
    if (rc < 0) return rc;
    if (getenv("ADPCM_FILL"))
        for (int i = 0; i < AV_NUM_DATA_POINTERS && frame->buf[i]; i++)
            memset(frame->buf[i]->data, atoi(getenv("ADPCM_FILL")), frame->buf[i]->size);
    if (failing("aliasio")) {
        av_buffer_unref(&frame->buf[0]);
        frame->buf[0] = av_buffer_ref(borrowed->buf);
        if (!frame->buf[0]) return AVERROR(ENOMEM);
        frame->extended_data[0] = frame->data[0] = borrowed->data;
    }
    int planar = av_sample_fmt_is_planar(frame->format);
    int n = frame->nb_samples * 2 * (planar ? 1 : frame->ch_layout.nb_channels);
    for (int i = 0; i < AV_NUM_DATA_POINTERS && frame->buf[i]; i++) {
        AVBufferRef *owner = frame->buf[i];
        frame->buf[i] = av_buffer_create(owner->data, owner->size, on_frame, owner, 0);
        if (!frame->buf[i]) { frame->buf[i] = owner; return AVERROR(ENOMEM); }
        frame_new++;
    }
    if (failing("shortout")) {
        AVBufferRef *ref = av_frame_get_plane_buffer(frame, 0);
        ref->size = frame->extended_data[0] - ref->data + n - 1;
    }
    if (failing("overlap") && planar && frame->ch_layout.nb_channels > 1)
        frame->extended_data[1] = frame->extended_data[0] + 2;
    return failing("after") ? AVERROR(ENOMEM) : 0;
}

static void emit(const AVFrame *f)
{
    uint8_t h[4];
    int n = f->nb_samples * f->ch_layout.nb_channels * av_get_bytes_per_sample(f->format);
    int planes = av_sample_fmt_is_planar(f->format) ? f->ch_layout.nb_channels : 1;
    AV_WB32(h, n); fwrite(h, 1, 4, stdout);
    for (int i = 0; i < planes; i++) fwrite(f->extended_data[i], 1, n / planes, stdout);
}

int main(int argc, char **argv)
{
    if (argc != 5) return 2;
    int ch = atoi(argv[2]), direct = !strcmp(argv[4], "direct");
    const AVCodec *codec = avcodec_find_decoder_by_name(argv[1]);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *f = av_frame_alloc(), *held = av_frame_alloc();
    AVPacket *p = av_packet_alloc();
    if (!codec || !ctx || !f || !held || !p) return 2;
    fault = getenv("ADPCM_FAULT");
    av_log_set_level(AV_LOG_QUIET);
    av_channel_layout_default(&ctx->ch_layout, ch);
    ctx->block_align = atoi(argv[3]); ctx->thread_count = 1; ctx->sample_rate = 22050;
    ctx->pkt_timebase = (AVRational){1, 22050};
#ifndef N64_DEFAULT_BUFFER
    ctx->get_buffer2 = get_frame;
#endif
    const char *hex=getenv("N64_CODEBOOK");
    if (hex && strcmp(hex,"-")) {
        ctx->extradata_size=strlen(hex)/2;
        ctx->extradata=av_mallocz(ctx->extradata_size+AV_INPUT_BUFFER_PADDING_SIZE);
        if (!ctx->extradata) return 2;
        for (int i=0;i<ctx->extradata_size;i++) {
            unsigned byte;
            if (sscanf(hex+2*i,"%2x",&byte)!=1) return 2;
            ctx->extradata[i]=byte;
        }
    }
    int rc = avcodec_open2(ctx, codec, NULL);
    fprintf(stderr, "OPEN %d %d\n", rc, ctx->sample_fmt);
    if (rc < 0) goto close;
    for (step = 0;; step++) {
        uint8_t h[4];
        if (fread(h, 1, 4, stdin) != 4) break;
        unsigned size = AV_RB32(h);
        if (size == UINT32_MAX) { avcodec_flush_buffers(ctx); fprintf(stderr, "FLUSH %d\n", step); continue; }
        if (av_new_packet(p, failing("aliasio") ? 4 * size + 64 : size) < 0 ||
            fread(p->data, 1, size, stdin) != size) return 2;
        p->size = size;
        borrowed = p;
        AVBufferRef *owner = p->buf;
        p->buf = av_buffer_create(owner->data, owner->size, on_input, owner, 0);
        if (!p->buf) return 2;
        input_new++;
        if (failing("shortin") && size) p->buf->size = p->data - p->buf->data + size - 1;
        p->pts = 47 + step;
        int got = 0, result = 0;
        rc = direct ? ffcodec(codec)->cb.decode(ctx, f, &got, p) : avcodec_send_packet(ctx, p);
        if (direct && size) memset(p->data, 0xab, size);
        av_packet_unref(p);
        if (!direct) { result = avcodec_receive_frame(ctx, f); got = result >= 0; }
        if (got) {
            emit(f);
            if (!held->buf[0] && av_frame_ref(held, f) < 0) return 2;
        }
        fprintf(stderr,"CALL %d %d %d %d %d %d %d %d %d\n",step,rc,result,got,got?f->nb_samples:0,
                input_new,input_free,frame_new,frame_free);
        av_frame_unref(f);
    }
close:
    avcodec_free_context(&ctx);
    fprintf(stderr,"CLOSE %d %d %d %d\n",input_new,input_free,frame_new,frame_free);
    if (held->buf[0]) emit(held);
    av_frame_free(&held); av_frame_free(&f); av_packet_free(&p);
    fprintf(stderr,"RELEASE %d %d %d %d\n",input_new,input_free,frame_new,frame_free);
    return input_new!=input_free || frame_new!=frame_free;
}
