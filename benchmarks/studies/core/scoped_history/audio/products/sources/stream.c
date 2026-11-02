#define _GNU_SOURCE
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <valgrind/callgrind.h>
#include "libavutil/channel_layout.h"
#include "libavutil/opt.h"
#include "libswresample/swresample.h"

#ifndef INPUT_FRAMES
#define INPUT_FRAMES 48000
#endif
enum { frames=INPUT_FRAMES, room=frames==48000 ? 45000 : (frames*441+479)/480+128 };
typedef struct { SwrContext *swr; uint8_t *pcm[2]; int used; } Run;
static uint64_t now(clockid_t c) {
    struct timespec t; assert(!clock_gettime(c,&t));return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
int main(int argc,char **argv) {
    assert(argc==6); int bits=atoi(argv[1]),taps=atoi(argv[2]),linear=atoi(argv[3]),repeat=atoi(argv[4]);
    int unit=bits/8; assert((unit==2||unit==4)&&repeat>0&&repeat<=64);
    enum AVSampleFormat fmt=unit==2?AV_SAMPLE_FMT_S16P:AV_SAMPLE_FMT_S32P;
    AVChannelLayout stereo=AV_CHANNEL_LAYOUT_STEREO;
    uint8_t *planes[2]={malloc(frames*unit),malloc(frames*unit)};
    for(int ch=0;ch<2;ch++){
        uint32_t seed=197811u+ch;
        for(int i=0;i<frames;i++){
            seed=seed*1664525u+1013904223u;
            int16_t v=(int16_t)(seed>>16)/2;
            if(unit==2)memcpy(planes[ch]+unit*i,&v,2);
            else {int32_t wide=(int32_t)v*65536+(int32_t)((seed>>1)&8191);memcpy(planes[ch]+unit*i,&wide,4);}
        }
    }
    Run *runs=calloc(repeat,sizeof *runs);
    for(int i=0;i<repeat;i++){
        Run *r=runs+i;assert(!swr_alloc_set_opts2(&r->swr,&stereo,fmt,44100,&stereo,fmt,48000,0,NULL));
        assert(!av_opt_set(r->swr,"internal_sample_fmt",unit==2?"s16p":"s32p",0));
        assert(!av_opt_set_int(r->swr,"filter_size",taps,0));
        assert(!av_opt_set_int(r->swr,"phase_shift",3,0));
        assert(!av_opt_set_int(r->swr,"exact_rational",0,0));
        assert(!av_opt_set_int(r->swr,"linear_interp",linear,0)); assert(!swr_init(r->swr));
        for(int ch=0;ch<2;ch++){r->pcm[ch]=malloc(room*unit);memset(r->pcm[ch],0x7e,room*unit);}
    }
    int counts[]={257,691,384,773};uint64_t wall=now(CLOCK_MONOTONIC_RAW),cpu=now(CLOCK_PROCESS_CPUTIME_ID);
    CALLGRIND_START_INSTRUMENTATION;
    for(int i=0;i<repeat;i++){
        Run *r=runs+i;int pos=0,block=0,n=0;
        while(pos<frames){
            int count=counts[(block++)&3];if(count>frames-pos)count=frames-pos;
            const uint8_t *in[]={planes[0]+pos*unit,planes[1]+pos*unit};
            uint8_t *out[]={r->pcm[0]+n*unit,r->pcm[1]+n*unit};
            int got=swr_convert(r->swr,out,room-n,in,count);assert(got>=0&&got<=room-n);pos+=count;n+=got;
        }
        for(;;){
            uint8_t *out[]={r->pcm[0]+n*unit,r->pcm[1]+n*unit};
            int got=swr_convert(r->swr,out,room-n,NULL,0);assert(got>=0&&got<=room-n);
            if(!got)break;n+=got;
        }
        r->used=n;
    }
    CALLGRIND_STOP_INSTRUMENTATION;cpu=now(CLOCK_PROCESS_CPUTIME_ID)-cpu;wall=now(CLOCK_MONOTONIC_RAW)-wall;
    if (frames==48000) assert(runs[0].used==44100);
    else assert(runs[0].used>0 && runs[0].used<=room);
    for(int i=1;i<repeat;i++){
        assert(runs[i].used==runs[0].used);
        for(int ch=0;ch<2;ch++)assert(!memcmp(runs[i].pcm[ch],runs[0].pcm[ch],runs[0].used*unit));
    }
    FILE *file=fopen(argv[5],"rb");int n=runs[0].used*unit;
    if(file){uint8_t *gold=malloc(n);for(int ch=0;ch<2;ch++){assert(fread(gold,1,n,file)==(size_t)n);assert(!memcmp(gold,runs[0].pcm[ch],n));}assert(fgetc(file)==EOF);free(gold);}
    else{file=fopen(argv[5],"wb");assert(file);for(int ch=0;ch<2;ch++)assert(fwrite(runs[0].pcm[ch],1,n,file)==(size_t)n);}
    assert(!fclose(file));
    for(int i=0;i<repeat;i++){swr_free(&runs[i].swr);free(runs[i].pcm[0]);free(runs[i].pcm[1]);}
    printf("{\"pid\":%d,\"frames\":%d,\"cpu\":%lu,\"wall\":%lu,\"streams\":%d}\n",getpid(),n/unit,cpu,wall,repeat);
}
