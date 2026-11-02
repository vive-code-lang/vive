/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"

typedef struct Movie { AVFormatContext *demux; AVPacket **packets; int stream, count; } Movie;

static int load(Movie *movie, const char *path)
{
    int ret = avformat_open_input(&movie->demux,path,NULL,NULL);
    if (ret < 0 || (ret=avformat_find_stream_info(movie->demux,NULL)) < 0)
        return ret;
    movie->stream = av_find_best_stream(movie->demux,AVMEDIA_TYPE_VIDEO,-1,-1,NULL,0);
    if (movie->stream < 0)
        return movie->stream;
    for (;;) {
        AVPacket *packet = av_packet_alloc();
        if (!packet)
            return AVERROR(ENOMEM);
        ret = av_read_frame(movie->demux,packet);
        if (ret < 0) {
            av_packet_free(&packet);
            return ret == AVERROR_EOF ? 0 : ret;
        }
        if (packet->stream_index != movie->stream) {
            av_packet_free(&packet);
            continue;
        }
        if ((ret=av_dynarray_add_nofree(&movie->packets,&movie->count,packet)) < 0) {
            av_packet_free(&packet);
            return ret;
        }
    }
}

static uint64_t now(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW,&ts);
    return ts.tv_sec*UINT64_C(1000000000) + ts.tv_nsec;
}

int main(int argc, char **argv)
{
    Movie movie={0};
    int repeats, timed;
    if (argc != 5 || (repeats=atoi(argv[3])) <= 0 || load(&movie,argv[1]) < 0)
        return 1;
    timed=!strcmp(argv[4],"clock");
    if (!timed && strcmp(argv[4],"proof"))
        return 1;
    FILE *file = fopen(argv[2],"rb");
    if (!file || fseek(file,0,SEEK_END))
        return 1;
    long expected = ftell(file);
    rewind(file);
    uint8_t *gold = av_malloc(expected);
    if (!gold || fread(gold,1,expected,file) != expected)
        return 1;
    fclose(file);
    const AVCodecParameters *par=movie.demux->streams[movie.stream]->codecpar;
    if (par->codec_id != AV_CODEC_ID_AURA2)
        return 2;
    const AVCodec *codec=avcodec_find_decoder(par->codec_id);
    AVFrame *frame=av_frame_alloc();
    int framebytes=av_image_get_buffer_size(AV_PIX_FMT_YUV422P,par->width,par->height,1);
    uint8_t *scratch=av_malloc(framebytes);
    if (!frame || !codec || !scratch)
        return 2;
    uint64_t elapsed=0;
    int frames=0,invalid=0;
    for (int r=0;r<repeats;r++) {
        AVCodecContext *ctx=avcodec_alloc_context3(codec);
        if (!ctx || avcodec_parameters_to_context(ctx,par)<0)
            return 2;
        ctx->thread_count=1;
        if (avcodec_open2(ctx,codec,NULL)<0)
            return 2;
        frames=invalid=0;
        for (int i=0;i<movie.count;i++) {
            uint64_t begin=timed ? now() : 0;
            int ret=avcodec_send_packet(ctx,movie.packets[i]);
            if (ret>=0)
                ret=avcodec_receive_frame(ctx,frame);
            if (timed)
                elapsed+=now()-begin;
            if (ret==AVERROR_INVALIDDATA) {
                invalid++;
                continue;
            }
            if (ret<0 || frame->format!=AV_PIX_FMT_YUV422P || av_image_copy_to_buffer(scratch,framebytes,(const uint8_t *const *)frame->data,
                frame->linesize,frame->format,frame->width,frame->height,1)!=framebytes ||
                (int64_t)(frames+1)*framebytes>expected || memcmp(scratch,gold+(int64_t)frames*framebytes,framebytes))
                return 3;
            frames++;
            av_frame_unref(frame);
        }
        if (invalid != 0 || (int64_t)frames*framebytes != expected)
            return 4;
        avcodec_free_context(&ctx);
    }
    printf("{\"packets\":%d,\"frames\":%d,\"invalid\":%d,\"bytes\":%ld,\"repeat\":%d,\"elapsed_ns\":%"PRIu64"}\n",movie.count,frames,invalid,expected,repeats,elapsed);
    for (int i=0;i<movie.count;i++)
        av_packet_free(&movie.packets[i]);
    av_free(movie.packets);
    avformat_close_input(&movie.demux);
    av_frame_free(&frame);av_free(scratch);av_free(gold);
    return 0;
}
