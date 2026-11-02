#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <stdbool.h>
#include <inttypes.h>
#include <stdio.h>
#include <time.h>
#include <stdlib.h>
static uint64_t wall_start,cpu_start,wall_ns,cpu_ns,intervals;
static uint64_t now(clockid_t clock) {struct timespec t; assert(!clock_gettime(clock,&t));return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;}
__attribute__((noinline)) void xatu_clock_begin(void) { cpu_start=now(CLOCK_THREAD_CPUTIME_ID); wall_start=now(CLOCK_MONOTONIC_RAW); }
__attribute__((noinline)) void xatu_clock_end(void) { uint64_t w=now(CLOCK_MONOTONIC_RAW),c=now(CLOCK_THREAD_CPUTIME_ID);wall_ns+=w-wall_start;cpu_ns+=c-cpu_start;++intervals; }
extern bool vive_ascii_mut_work(const uint8_t*,size_t,uint64_t,uint64_t*);
int main(int argc,char** argv) {
 if (argc!=6) return 2;
 uint64_t n=strtoull(argv[1],0,10),shape=strtoull(argv[2],0,10),method=strtoull(argv[3],0,10),reps=strtoull(argv[4],0,10),expected=strtoull(argv[5],0,10),h=0;

    uint8_t *src=malloc(n?n:1);
    assert(src);
    const uint8_t mixed[]={0xc3,0xa9,'s','Z'},non_ascii[]={0xc3,0xa9};
    for(size_t i=0;i<n;i++) {
        switch(shape) {
            case 0:src[i]='a'+i%26;break;
            case 1:src[i]='A'+i%26;break;
            case 2:src[i]="aB3@"[i%4];break;
            case 3:src[i]=mixed[i%4];break;
            default:src[i]=non_ascii[i%2];break;
        }
    }
    if(n && src[n-1]==0xc3)src[n-1]='!';
 assert(vive_ascii_mut_work(src,n,method,&h) && h==expected);
 wall_ns=cpu_ns=intervals=0;
 for(uint64_t i=0;i<reps;++i) assert(vive_ascii_mut_work(src,n,method,&h) && h==expected);
 assert(intervals==reps && wall_ns>0 && cpu_ns>0);
 free(src);
 printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",intervals,h,wall_ns,cpu_ns);
}
