/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavutil/frame.h"
#include "libavutil/pixfmt.h"
#include "libavutil/samplefmt.h"

#define CHECK(x) do { if (!(x)) { fprintf(stderr,"AVFrame cost %d: %s\n",__LINE__,#x);exit(1); } } while (0)
static uint64_t now(void)
{
    struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
static AVFrame *source(int audio,int n)
{
    AVFrame *f=av_frame_alloc();CHECK(f);
    if (audio) {
        f->format=AV_SAMPLE_FMT_S32P;f->nb_samples=71;f->sample_rate=48000;
        av_channel_layout_default(&f->ch_layout,10);
    } else {
        f->format=AV_PIX_FMT_YUV420P;f->width=65;f->height=33;
    }
    CHECK(!av_frame_get_buffer(f,32));
    int planes=audio?10:3;
    for(int i=0;i<planes;i++)f->extended_data[i][0]=(uint8_t)(31+8*n+i);
    f->pts=19+n;
    return f;
}
int main(int argc,char **argv)
{
    CHECK(argc==3);int audio=!strcmp(argv[1],"audio"),n=atoi(argv[2]);
    CHECK(n>0 && (audio || !strcmp(argv[1],"video")));
    AVFrame *sources[]={source(audio,0),source(audio,1)};
    AVFrame *slots[8],*transfer=av_frame_alloc(),*held=av_frame_alloc();CHECK(transfer&&held);
    for (unsigned i=0;i<8;i++) { slots[i]=av_frame_alloc();CHECK(slots[i]); }
    uint64_t observed=0,start=now();
    for (int i=0;i<n;i++) {
        AVFrame *src=sources[(i>>3)&1],*dst=slots[i%8];
        CHECK(!av_frame_replace(dst,src));
        AVFrame *duplicate=av_frame_clone(dst);CHECK(duplicate && !av_frame_is_writable(dst));
        av_frame_move_ref(transfer,duplicate);
        CHECK(duplicate->extended_data==duplicate->data && !duplicate->buf[0]);
        av_frame_free(&duplicate);CHECK(!duplicate && !av_frame_ref(held,transfer));
        for (int p=0;p<(audio?10:3);p++) {
            CHECK(held->extended_data[p]==src->extended_data[p] && held->pts==src->pts);
            observed+=held->extended_data[p][0];
        }
        av_frame_unref(held);av_frame_unref(transfer);
    }
    uint64_t elapsed=now()-start;
    for (unsigned i=0;i<8;i++)av_frame_free(&slots[i]);
    for (unsigned i=0;i<2;i++) {
        CHECK(av_buffer_get_ref_count(sources[i]->buf[0])==1);
        if (audio) CHECK(av_buffer_get_ref_count(sources[i]->extended_buf[1])==1);
        av_frame_free(&sources[i]);
    }
    av_frame_free(&held);av_frame_free(&transfer);
    printf("%s %d %"PRIu64" %"PRIu64"\n",argv[1],n,observed,elapsed);
    return 0;
}
