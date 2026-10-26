/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"

typedef struct Trace {
    AVCodecContext *ctx;
    AVFrame *out, *held;
    AVPacket **packets;
    unsigned width, height, count, first;
} Trace;

static uint32_t word(FILE *f)
{
    uint8_t bytes[4];
    if (fread(bytes,1,4,f) != 4)
        abort();
    return AV_RL32(bytes);
}

static void load(Trace *t, const char *path)
{
    FILE *f=fopen(path,"rb");
    if (!f)
        abort();
    t->width=word(f); t->height=word(f); t->count=word(f); t->first=word(f);
    t->packets=calloc(t->count,sizeof(*t->packets));
    for (unsigned i=0;i<t->count;++i) {
        uint32_t n=word(f);
        t->packets[i]=av_packet_alloc();
        if (n>INT_MAX || !t->packets[i] || av_new_packet(t->packets[i],(int)n)<0 ||
            fread(t->packets[i]->data,1,n,f)!=n)
            abort();
    }
    fclose(f);
    const AVCodec *codec=avcodec_find_decoder(AV_CODEC_ID_QTRLE);
    t->ctx=avcodec_alloc_context3(codec);
    t->out=av_frame_alloc(); t->held=av_frame_alloc();
    t->ctx->width=t->width; t->ctx->height=t->height; t->ctx->bits_per_coded_sample=24;
    t->ctx->thread_count=1;
    if (avcodec_open2(t->ctx,codec,NULL)<0)
        abort();
}

static uint64_t decode(Trace *t, unsigned i, unsigned hold, uint64_t sum, FILE *file)
{
    if (avcodec_send_packet(t->ctx,t->packets[i]) < 0 || avcodec_receive_frame(t->ctx,t->out) < 0)
        abort();
    const uint8_t *first=t->out->data[0];
    int stride=t->out->linesize[0];
    if (file) {
        for(unsigned y=0;y<t->height;++y)
            if (fwrite(first+(ptrdiff_t)y*stride,3,t->width,file)!=t->width)
                abort();
    }
    const uint8_t *middle=first+(ptrdiff_t)(t->height/3)*stride+3*(t->width/3);
    const uint8_t *last=first+(ptrdiff_t)(t->height-1)*stride+3*(t->width-1);
    sum = 65599*sum + ((uint32_t)first[0]<<16) + ((uint32_t)middle[1]<<8) + last[2];
    if (hold) {
        av_frame_unref(t->held);
        av_frame_move_ref(t->held,t->out);
    } else {
        av_frame_unref(t->out);
    }
    return sum;
}

static uint64_t ns(void)
{
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC,&now))
        abort();
    return (uint64_t)now.tv_sec*1000000000+now.tv_nsec;
}

int main(int argc, char **argv)
{
    if(argc!=6)
        return 2;
    Trace t={0};
    load(&t,argv[1]);
    unsigned hold=atoi(argv[2]), loops=atoi(argv[3]);
    const int qualify=!strcmp(argv[4],"qualify");
    if ((t.first!=0 && t.first!=1) || t.first>=t.count || !loops)
        return 2;
    if (t.first)
        decode(&t,0,hold,0,NULL);
    FILE *file=qualify ? fopen(argv[5],"wb") : NULL;
    if (qualify && !file)
        abort();
    if (!qualify) {
        for(unsigned i=t.first;i<t.count;++i)
            decode(&t,i,hold,0,NULL);
    }
    uint64_t sum=0,begin=qualify ? 0 : ns();
    for(unsigned s=0;s<loops;++s)
        for(unsigned i=t.first;i<t.count;++i)
            sum=decode(&t,i,hold,sum,file);
    uint64_t elapsed=qualify ? 0 : ns()-begin;
    if (file)
        fclose(file);
    printf("%" PRIu64 " %u %" PRIu64 "\n",elapsed,loops*(t.count-t.first),sum);
    for(unsigned i=0;i<t.count;++i)
        av_packet_free(&t.packets[i]);
    free(t.packets);
    av_frame_free(&t.out); av_frame_free(&t.held); avcodec_free_context(&t.ctx);
    return 0;
}
