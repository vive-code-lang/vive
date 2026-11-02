/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavformat/avformat.h"
#include "libavformat/mux.h"


typedef struct Input {
    AVFormatContext *fmt;
    AVPacket **packets;
    int count;
} Input;

static int read_input(const char *film, Input *input)
{
    AVPacket *packet;
    int err=avformat_open_input(&input->fmt, film, NULL, NULL);
    if (err<0 || (err=avformat_find_stream_info(input->fmt, NULL))<0)
        return err;
    for (;;) {
        packet=av_packet_alloc();
        if (!packet)
            return AVERROR(ENOMEM);
        err=av_read_frame(input->fmt, packet);
        if (err<0) {
            av_packet_free(&packet);
            return err==AVERROR_EOF ? 0 : err;
        }
        err=av_dynarray_add_nofree(&input->packets,&input->count,packet);
        if (err<0) {
            av_packet_free(&packet);
            return err;
        }
    }
}

static int start_mux(const Input *input, const char *name, AVFormatContext **target)
{
    AVFormatContext *out;
    int err=avformat_alloc_output_context2(target,NULL,name,NULL);
    if (err<0)
        return err;
    out=*target;
    out->flags|=AVFMT_FLAG_BITEXACT;
    for (unsigned i=0;i<input->fmt->nb_streams;i++) {
        AVStream *stream=avformat_new_stream(out,NULL);
        if (!stream)
            return AVERROR(ENOMEM);
        err=avcodec_parameters_copy(stream->codecpar,input->fmt->streams[i]->codecpar);
        if (err<0)
            return err;
        stream->time_base=input->fmt->streams[i]->time_base;
        stream->sample_aspect_ratio=input->fmt->streams[i]->sample_aspect_ratio;
    }
    if ((err=avio_open_dyn_buf(&out->pb))<0)
        return err;
    const FFOutputFormat *format=ffofmt(out->oformat);
    return format->init ? format->init(out) : 0;
}

static uint64_t nanos(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW,&ts);
    return ts.tv_sec*UINT64_C(1000000000)+ts.tv_nsec;
}

int main(int argc,char **argv)
{
    Input input={0};
    uint8_t *first=NULL;
    uint64_t elapsed=0;
    int first_size=0, repeats, err, clocked;
    if (argc!=6 || (repeats=atoi(argv[3]))<=0 || (err=read_input(argv[1],&input))<0)
        return 1;
    clocked=!strcmp(argv[5],"clock");
    if (!clocked && strcmp(argv[5],"proof"))
        return 1;
    for (int i=0;i<repeats;i++) {
        AVFormatContext *out=NULL;
        uint8_t *wire;
        if (start_mux(&input,argv[2],&out)<0)
            return 2;
        const FFOutputFormat *format=ffofmt(out->oformat);
        uint64_t begin=clocked ? nanos() : 0;
        if (format->write_header && format->write_header(out)<0)
            return 3;
        for (int j=0;j<input.count;j++) {
            if (format->write_packet(out,input.packets[j])<0)
                return 4;
        }
        if (format->write_trailer && format->write_trailer(out)<0)
            return 5;
        if (clocked)
            elapsed+=nanos()-begin;
        int size=avio_close_dyn_buf(out->pb,&wire);
        if (size<0)
            return 6;
        if (!i) {
            first=wire;
            first_size=size;
        } else {
            if (first_size!=size || memcmp(first,wire,size))
                return 7;
            av_free(wire);
        }
        if (format->deinit)
            format->deinit(out);
        avformat_free_context(out);
    }
    for (int i=0;i<input.count;i++)
        av_packet_free(&input.packets[i]);
    av_free(input.packets);
    avformat_close_input(&input.fmt);
    FILE *gold=fopen(argv[4],"wb");
    if (!gold || fwrite(first,1,first_size,gold)!=(size_t)first_size || fclose(gold))
        return 8;
    av_free(first);
    printf("{\"packets\":%d,\"repeats\":%d,\"wire_bytes\":%d,\"elapsed_ns\":%"PRIu64"}\n",input.count,repeats,first_size,elapsed);
    return 0;
}
