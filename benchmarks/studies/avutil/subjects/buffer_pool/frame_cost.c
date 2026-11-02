/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Time pinned libavfilter's frame pool with eight frames live at a time. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavfilter/framepool.h"
#include "libavutil/buffer.h"
#include "libavutil/pixfmt.h"
#include "libavutil/samplefmt.h"

enum { HELD=8 };
static unsigned fresh;
static AVBufferRef *video_alloc(size_t size) { fresh++;return av_buffer_alloc(size); }
static uint8_t value(unsigned i,unsigned plane) { return (uint8_t)(31*i+73*plane+19); }
static uint64_t now(void)
{
    struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);
    return 1000000000ull*t.tv_sec+t.tv_nsec;
}
static void verify_and_drop(AVFrame **frame,unsigned id,unsigned planes)
{
    for(unsigned p=0;p<planes;p++)if((*frame)->extended_data[p][0]!=value(id,p))exit(1);
    av_frame_free(frame);
}
int main(int argc,char **argv)
{
    if(argc!=3)return 2;
    int video=!strcmp(argv[1],"video");
    unsigned count=(unsigned)strtoul(argv[2],NULL,10), planes=video?3:10;
    if(count<HELD || (!video && strcmp(argv[1],"audio")))return 2;
    FFFramePool *pool=video?ff_frame_pool_video_init(video_alloc,65,33,AV_PIX_FMT_YUV420P,32):
        ff_frame_pool_audio_init(NULL,10,71,AV_SAMPLE_FMT_S32P,32);
    if(!pool)return 1;
    AVFrame *frames[HELD]={0};unsigned ids[HELD]={0};
    uint64_t start=now();
    for(unsigned i=0;i<count;i++) {
        unsigned at=i%HELD;
        AVFrame *next=ff_frame_pool_get(pool);if(!next)return 1;
        for(unsigned p=0;p<planes;p++)next->extended_data[p][0]=value(i,p);
        if(frames[at])verify_and_drop(&frames[at],ids[at],planes);
        frames[at]=next;ids[at]=i;
    }
    ff_frame_pool_uninit(&pool);
    for(unsigned i=0;i<HELD;i++)verify_and_drop(&frames[i],ids[i],planes);
    uint64_t elapsed=now()-start;
    if(video && fresh!=(HELD+1)*planes)return 1;
    printf("%s %u %u %u %u %llu\n",argv[1],count,planes*count,HELD,fresh,(unsigned long long)elapsed);
    return 0;
}
