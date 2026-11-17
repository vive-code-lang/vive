/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/display.h"
#include "libavutil/opt.h"

typedef struct Allocation {
    int fail_at;
    int calls;
} Allocation;

static int allocate(AVCodecContext *ctx, AVPacket *pkt, int flags)
{
    Allocation *alloc = ctx->opaque;
    if (++alloc->calls == alloc->fail_at)
        return AVERROR(ENOMEM);
    return avcodec_default_get_encode_buffer(ctx, pkt, flags);
}

static AVFrame *make_frame(int index)
{
    static const uint8_t tiff[] = {'I','I',42,0,8,0,0,0,0,0,0,0,0,0};
    AVFrame *f = av_frame_alloc();
    f->width = 17;
    f->height = 13;
    f->format = AV_PIX_FMT_RGBA;
    f->pts = index * 7;
    f->duration = 7;
    if (av_frame_get_buffer(f, 32) < 0)
        exit(2);
    for (int y = 0; y < f->height; y++)
        for (int x = 0; x < 4*f->width; x++)
            f->data[0][y*f->linesize[0]+x] = (uint8_t)(x*11 + y + ((x/4+y)%5 == index));
    AVFrameSideData *exif = av_frame_new_side_data(f, AV_FRAME_DATA_EXIF, sizeof(tiff));
    memcpy(exif->data, tiff, sizeof(tiff));
    AVFrameSideData *display = av_frame_new_side_data(f, AV_FRAME_DATA_DISPLAYMATRIX, 9*sizeof(int32_t));
    av_display_rotation_set((int32_t *)display->data, 90);
    AVFrameSideData *icc = av_frame_new_side_data(f, AV_FRAME_DATA_ICC_PROFILE, 513);
    for (size_t i = 0; i < icc->size; i++)
        icc->data[i] = (uint8_t)(i^(i>>3));
    av_dict_set(&icc->metadata, "name", "A profile name long enough to exercise the seventy-nine byte PNG keyword limit including truncation", 0);
    f->opaque_ref = av_buffer_alloc(2);
    f->opaque_ref->data[0] = (uint8_t)index;
    f->opaque_ref->data[1] = 173;
    return f;
}

static void receive(AVCodecContext *ctx, AVPacket *pkt)
{
    int ret;
    while ((ret = avcodec_receive_packet(ctx, pkt)) >= 0) {
        printf("packet %lld %lld %lld %d %d %d\n", (long long)pkt->pts, (long long)pkt->dts,
               (long long)pkt->duration, pkt->flags, pkt->side_data_elems, pkt->size);
        for (int i = 0; i < pkt->side_data_elems; i++) {
            printf("side %d %zu\n",pkt->side_data[i].type,pkt->side_data[i].size);
            fwrite(pkt->side_data[i].data,1,pkt->side_data[i].size,stdout);
        }
        if (pkt->opaque_ref)
            fwrite(pkt->opaque_ref->data,1,pkt->opaque_ref->size,stdout);
        fwrite(pkt->data,1,pkt->size,stdout);
        av_packet_unref(pkt);
    }
    printf("receive %d\n", ret);
}

int main(int argc, char **argv)
{
    if (argc != 6)
        return 2;
    const AVCodec *codec = avcodec_find_encoder_by_name(argv[1]);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *pkt = av_packet_alloc();
    if (!codec || !ctx || !pkt)
        return 2;
    Allocation alloc = { .fail_at = atoi(argv[4]) };
    ctx->width = 17;
    ctx->height = 13;
    ctx->pix_fmt = AV_PIX_FMT_RGBA;
    ctx->time_base = (AVRational){1,100};
    ctx->thread_count = 1;
    ctx->flags |= AV_CODEC_FLAG_COPY_OPAQUE | AV_CODEC_FLAG_FRAME_DURATION;
    ctx->opaque = &alloc;
    ctx->get_encode_buffer = allocate;
    av_opt_set_int(ctx->priv_data, "dpi", atoi(argv[2]), 0);
    av_opt_set_int(ctx->priv_data, "dpm", atoi(argv[3]), 0);
    int ret = avcodec_open2(ctx, codec, NULL);
    printf("open %d\n", ret);
    if (ret >= 0) {
        for (int i = 0; i < atoi(argv[5]); i++) {
            AVFrame *f = make_frame(i);
            printf("send %d\n", avcodec_send_frame(ctx, f));
            av_frame_free(&f);
            receive(ctx, pkt);
        }
        printf("flush %d\n", avcodec_send_frame(ctx, NULL));
        receive(ctx, pkt);
    }
    printf("allocations %d\n", alloc.calls);
    av_packet_free(&pkt);
    avcodec_free_context(&ctx);
    return ferror(stdout);
}
