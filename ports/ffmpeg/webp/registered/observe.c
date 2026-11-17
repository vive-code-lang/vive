/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"

static int prefill(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    int ret = avcodec_default_get_buffer2(ctx, frame, flags);
    if (ret >= 0)
        for (int i = 0; i < AV_NUM_DATA_POINTERS; i++)
            if (frame->buf[i])
                memset(frame->buf[i]->data, 0x61, frame->buf[i]->size);
    return ret;
}

static int frames(AVCodecContext *ctx, AVFrame *frame)
{
    int ret;
    while ((ret = avcodec_receive_frame(ctx, frame)) >= 0) {
        int bytes = av_image_get_buffer_size(frame->format, frame->width, frame->height, 1);
        uint8_t *pixels = av_malloc(bytes);
        if (!pixels || av_image_copy_to_buffer(pixels, bytes, (const uint8_t * const *)frame->data,
                                              frame->linesize, frame->format, frame->width, frame->height, 1) != bytes)
            exit(2);
        printf("frame %d %d %d %d %d %d %d %d %d\n", frame->width, frame->height, frame->format,
               frame->flags, frame->pict_type, frame->colorspace, frame->color_range, frame->nb_side_data, bytes);
        for (int i = 0; i < frame->nb_side_data; i++) {
            AVFrameSideData *sd = frame->side_data[i];
            printf("side %d %zu\n", sd->type, sd->size);
            fwrite(sd->data, 1, sd->size, stdout);
        }
        const AVDictionaryEntry *entry = NULL;
        printf("tags %d\n", av_dict_count(frame->metadata));
        while ((entry = av_dict_iterate(frame->metadata, entry))) {
            size_t key = strlen(entry->key), value = strlen(entry->value);
            printf("tag %zu %zu\n", key, value);
            fwrite(entry->key, 1, key, stdout);
            fwrite(entry->value, 1, value, stdout);
        }
        fwrite(pixels, 1, bytes, stdout);
        av_free(pixels);
        av_frame_unref(frame);
    }
    return ret;
}

int main(int argc, char **argv)
{
    if (argc < 6)
        return 2;
    AVCodecContext *ctx = avcodec_alloc_context3(avcodec_find_decoder(AV_CODEC_ID_WEBP));
    AVPacket *pkt = av_packet_alloc();
    AVFrame *frame = av_frame_alloc();
    ctx->thread_count = atoi(argv[1]);
    ctx->skip_loop_filter = atoi(argv[2]);
    ctx->skip_frame = atoi(argv[3]);
    if (atoi(argv[4]))
        ctx->get_buffer2 = prefill;
    if (avcodec_open2(ctx, ctx->codec, NULL) < 0)
        return 2;
    for (int i = 5; i < argc; i++) {
        FILE *file = fopen(argv[i], "rb");
        if (!file || fseek(file, 0, SEEK_END))
            return 2;
        long size = ftell(file);
        if (size < 0 || fseek(file, 0, SEEK_SET) || av_new_packet(pkt, size) < 0 ||
            fread(pkt->data, 1, size, file) != (size_t)size)
            return 2;
        fclose(file);
        int ret = avcodec_send_packet(ctx, pkt);
        printf("send %d\n", ret);
        av_packet_unref(pkt);
        printf("receive %d\n", frames(ctx, frame));
    }
    printf("finish %d\n", avcodec_send_packet(ctx, NULL));
    printf("receive %d\n", frames(ctx, frame));
    av_frame_free(&frame);
    av_packet_free(&pkt);
    avcodec_free_context(&ctx);
    return ferror(stdout);
}
