/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavutil/common.h"
#include "libavutil/buffer.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"
#include "libavutil/intreadwrite.h"

static uint64_t ticks(clockid_t clock)
{
    struct timespec t;
    clock_gettime(clock, &t);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv)
{
    if (argc != 7)
        return 1;
    int parse = !strcmp(argv[1],"parse"), encode = !strcmp(argv[1],"encode");
    const AVCodec *codec = encode ? avcodec_find_encoder(AV_CODEC_ID_BMP) : avcodec_find_decoder(AV_CODEC_ID_BMP);
    enum AVPixelFormat format = av_get_pix_fmt(argv[2]);
    int width = atoi(argv[3]), height=atoi(argv[4]), loops=atoi(argv[6]);
    FILE *in = fopen(argv[5],"rb");
    if (!in || fseek(in,0,SEEK_END)) return 1;
    long bytes=ftell(in);
    rewind(in);
    uint8_t *data = av_mallocz(bytes+AV_INPUT_BUFFER_PADDING_SIZE);
    uint8_t *chunks = NULL;
    if (!data || fread(data,1,bytes,in) != bytes) return 1;
    fclose(in);
    AVCodecContext *ctx=avcodec_alloc_context3(codec);
    AVFrame *frame=av_frame_alloc();
    AVPacket *packet=av_packet_alloc();
    if (!ctx || !frame || !packet) return 2;
    ctx->thread_count=1;
    if (encode) {
        ctx->width=frame->width=width;ctx->height=frame->height=height;ctx->pix_fmt=frame->format=format;
        ctx->time_base=(AVRational){1,25};
        int row=av_image_get_linesize(format,width,0);
        if (av_frame_get_buffer(frame,32)<0) return 2;
        for (int y=0;y<height;y++) memcpy(frame->data[0]+y*frame->linesize[0],data+y*row,row);
        if (format==AV_PIX_FMT_PAL8) memcpy(frame->data[1],data+row*height,AVPALETTE_SIZE);
    } else if (parse) {
        size_t count = (bytes + 8191) / 8192;
        chunks = av_calloc(count, 8192 + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!chunks) return 2;
        for (size_t index=0; index<count; index++) {
            size_t start = index*8192;
            memcpy(chunks+index*(8192+AV_INPUT_BUFFER_PADDING_SIZE), data+start,
                   FFMIN(8192, bytes-start));
        }
    } else {
        packet->buf = av_buffer_create(data, bytes+AV_INPUT_BUFFER_PADDING_SIZE,
                                       av_buffer_default_free, NULL, 0);
        if (!packet->buf) return 2;
        packet->data = data;
        packet->size = bytes;
        data = NULL;
    }
    if (!parse && avcodec_open2(ctx,codec,NULL)<0) return 2;
    uint64_t packets=0, output=0, cpu=ticks(CLOCK_PROCESS_CPUTIME_ID), wall=ticks(CLOCK_MONOTONIC);
    for (int k=0;k<loops;k++) {
        if (parse) {
            AVCodecParserContext *p=av_parser_init(AV_CODEC_ID_BMP);
            for (size_t start=0;start<bytes;) {
                int n=FFMIN(8192,bytes-start),pos=0;
                const uint8_t *chunk = chunks+(start/8192)*(8192+AV_INPUT_BUFFER_PADDING_SIZE);
                while (pos<n) {
                    uint8_t *out;int size;
                    int used=av_parser_parse2(p,ctx,&out,&size,chunk+pos,n-pos,AV_NOPTS_VALUE,AV_NOPTS_VALUE,start+pos);
                    if (used<0 || (!used && !size)) return 3;
                    pos+=used;output+=size;packets+=size!=0;
                }
                start+=n;
            }
            uint8_t *out;int size;
            if (av_parser_parse2(p,ctx,&out,&size,NULL,0,AV_NOPTS_VALUE,AV_NOPTS_VALUE,bytes)<0) return 3;
            packets+=size!=0;output+=size;av_parser_close(p);
        } else if (encode) {
            frame->pts=k;
            if (avcodec_send_frame(ctx,frame)<0 || avcodec_receive_packet(ctx,packet)<0) return 4;
            output+=packet->size;packets++;av_packet_unref(packet);
        } else {
            if (avcodec_send_packet(ctx,packet)<0 || avcodec_receive_frame(ctx,frame)<0) return 5;
            packets++;output+=frame->width*frame->height;av_frame_unref(frame);
        }
    }
    wall=ticks(CLOCK_MONOTONIC)-wall;cpu=ticks(CLOCK_PROCESS_CPUTIME_ID)-cpu;
    printf("%"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64"\n",cpu,wall,packets,output);
    av_packet_free(&packet);av_frame_free(&frame);avcodec_free_context(&ctx);av_free(chunks);av_free(data);
}
