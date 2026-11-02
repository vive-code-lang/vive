/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavutil/mem.h"
#include "libavutil/samplefmt.h"
static uint64_t now(void) {struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;}
int main(int argc,char **argv) {
    if(argc!=3)return 1;
    int count=atoi(argv[2]),channels=!strcmp(argv[1],"s32p")?10:2;
    enum AVSampleFormat fmt=av_get_sample_fmt(argv[1]);
    if(fmt==AV_SAMPLE_FMT_NONE)return 2;
    int planes=av_sample_fmt_is_planar(fmt)?channels:1,bytes=av_get_bytes_per_sample(fmt)*(planes==1?channels:1);
    uint64_t sum=0,start=now();
    for(int i=0;i<count;i++) {
        uint8_t **image=NULL;int line=0;
        int size=av_samples_alloc_array_and_samples(&image,&line,channels,97,fmt,32);
        if(size<0 || !image || line<97*bytes)return 3;
        for(int p=0;p<planes;p++)for(int j=0;j<97*bytes;j++)image[p][j]=(uint8_t)(i+p+j);
        if(av_samples_copy(image,image,3,1,51,channels,fmt)<0 || av_samples_set_silence(image,55,17,channels,fmt)<0)return 4;
        for(int p=0;p<planes;p++) for(int j=0;j<97*bytes;j++) {
            int sample=j/bytes;uint8_t expected=(uint8_t)(i+p+j-((sample>=3&&sample<54)?2*bytes:0));
            if(sample>=55&&sample<72)expected=fmt==AV_SAMPLE_FMT_U8P?0x80:0;
            if(image[p][j]!=expected)return 5;
            sum+=image[p][j];
        }
        av_freep(&image[0]);av_freep(&image);
    }
    printf("%s %d %d %" PRIu64 " %" PRIu64 "\n",argv[1],count,planes,sum,now()-start);
    return 0;
}
