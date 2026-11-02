#define _POSIX_C_SOURCE 200809L
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>
#include <time.h>
#ifdef COUNT_REGION
#include <valgrind/callgrind.h>
#endif
extern bool lookup_prepare(uint64_t n,uint64_t shape);
extern bool lookup_run(uint64_t n,uint64_t shape,uint64_t *digest);
static bool armed;
static uint64_t cpu,wall,c0,w0,marks;
static uint64_t now(clockid_t clock){struct timespec ts;if(clock_gettime(clock,&ts))abort();return (uint64_t)ts.tv_sec*1000000000+ts.tv_nsec;}
bool set_removal_mark(uint64_t edge) {
    if(!armed)return true;
#ifdef COUNT_REGION
    CALLGRIND_TOGGLE_COLLECT;
#else
    if(edge==1){c0=now(CLOCK_THREAD_CPUTIME_ID);w0=now(CLOCK_MONOTONIC_RAW);}
    else{wall+=now(CLOCK_MONOTONIC_RAW)-w0;cpu+=now(CLOCK_THREAD_CPUTIME_ID)-c0;}
#endif
    marks+=edge==2;return true;
}
static uint64_t expected(uint64_t n,uint64_t shape) {
    uint64_t h=7,left=0;
    for(uint64_t i=0;i<n;++i){
        uint64_t id=(i*UINT32_C(2654435761)+109)&(n-1);
        if((shape&1)&&i%4==0){h=h*33+257;++left;}
        else {
            uint64_t len=7+(id&3)+((shape&2)?sizeof("scan/shared/path/")-1:0);
            uint64_t last='a'+((id+(id&3))%26);
            h=((h*33+len)*33+'r')*33+last;
        }
    }
    return h*33+left;
}
int main(int argc,char **argv){
    if(argc!=4)return 1;
    uint64_t n=strtoull(argv[1],0,10),shape=strtoull(argv[2],0,10),reps=strtoull(argv[3],0,10),result,want=expected(n,shape);
    if((n&(n-1))||!lookup_prepare(n,shape)||!lookup_run(n,shape,&result)||result!=want)return 2;
    armed=true;
    for(uint64_t j=0;j<reps;++j)if(!lookup_run(n,shape,&result)||result!=want)return 3;
    if(marks!=reps)return 4;
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\n",reps,wall,cpu);
}
