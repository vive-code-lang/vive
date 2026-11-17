/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"

static uint32_t word(FILE *src)
{
    uint8_t b[4];
    if (fread(b, 1, sizeof(b), src) != sizeof(b)) exit(2);
    return b[0] | b[1]<<8 | (uint32_t)b[2]<<16 | (uint32_t)b[3]<<24;
}

typedef struct Allocation {
    int fail_at;
    int count;
    int negative;
} Allocation;

static int buffer(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    Allocation *alloc = ctx->opaque;
    if (alloc->fail_at && ++alloc->count == alloc->fail_at)
        return AVERROR(ENOMEM);
    int ret = avcodec_default_get_buffer2(ctx, frame, flags);
    if (ret >= 0)
        for (int i = 0; i < AV_NUM_DATA_POINTERS; ++i)
            if (frame->buf[i])
                memset(frame->buf[i]->data, 0x61, frame->buf[i]->size);
    if (ret >= 0 && alloc->negative) {
        frame->data[0] += (frame->height - 1) * frame->linesize[0];
        frame->linesize[0] = -frame->linesize[0];
    }
    return ret;
}

static void receive(AVCodecContext *ctx, AVFrame *f)
{
    int r;
    while ((r = avcodec_receive_frame(ctx, f)) >= 0) {
        int n = av_image_get_buffer_size(f->format, f->width, f->height, 1);
        uint8_t *pixels = av_malloc(n);
        if (!pixels || av_image_copy_to_buffer(pixels, n, (const uint8_t * const *)f->data, f->linesize,
                                               f->format, f->width, f->height, 1) != n) exit(2);
        printf("frame %d %d %d %d %d %d %d %d %d %d %d/%d %d %d %d\n", f->width, f->height,
               f->format, f->pict_type, f->flags, f->color_primaries, f->color_trc, f->color_range,
               f->colorspace, f->alpha_mode, f->sample_aspect_ratio.num, f->sample_aspect_ratio.den,
               av_dict_count(f->metadata), f->nb_side_data, n);
        const AVDictionaryEntry *tag = NULL;
        while ((tag = av_dict_iterate(f->metadata, tag))) {
            printf("tag %zu %zu\n", strlen(tag->key), strlen(tag->value));
            fwrite(tag->key, 1, strlen(tag->key), stdout);
            fwrite(tag->value, 1, strlen(tag->value), stdout);
        }
        for (int j = 0; j < f->nb_side_data; j++) {
            AVFrameSideData *side = f->side_data[j];
            printf("side %d %zu\n", side->type, side->size);
            fwrite(side->data, 1, side->size, stdout);
        }
        fwrite(pixels, 1, n, stdout);
        av_free(pixels);
        av_frame_unref(f);
    }
    printf("receive %d\n", r);
}

int main(int argc, char **argv)
{
    if (argc != 10) return 2;
    const AVCodec *codec = avcodec_find_decoder_by_name(argv[1]);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *pkt = av_packet_alloc();
    FILE *src = fopen(argv[9], "rb");
    Allocation allocation = { .fail_at = atoi(argv[7]), .negative = atoi(argv[8]) };
    if (!ctx || !codec || !frame || !pkt || !src) return 2;
    ctx->err_recognition = atoi(argv[2]); ctx->skip_frame = atoi(argv[3]);
    ctx->strict_std_compliance = atoi(argv[4]); ctx->discard_damaged_percentage = atoi(argv[5]);
    ctx->thread_count = atoi(argv[6]); ctx->get_buffer2 = buffer; ctx->opaque = &allocation;
    ctx->extradata_size = word(src);
    if (ctx->extradata_size) {
        ctx->extradata = av_mallocz((size_t)ctx->extradata_size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!ctx->extradata || fread(ctx->extradata, 1, ctx->extradata_size, src) != ctx->extradata_size) return 2;
    }
    if (avcodec_open2(ctx, codec, NULL) < 0) return 2;
    int count = word(src);
    for (int i = 0; i < count; i++) {
        int flags = word(src), length = word(src);
        if (av_new_packet(pkt, length) < 0 || fread(pkt->data, 1, length, src) != length) return 2;
        pkt->flags = flags; pkt->pts = pkt->dts = i;
        printf("send %d\n", avcodec_send_packet(ctx, pkt));
        av_packet_unref(pkt);
        receive(ctx, frame);
    }
    printf("finish %d\n", avcodec_send_packet(ctx, NULL));
    receive(ctx, frame);
    fclose(src);
    av_frame_free(&frame); av_packet_free(&pkt); avcodec_free_context(&ctx);
    return ferror(stdout);
}
