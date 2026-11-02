#define _GNU_SOURCE
#include <stdint.h>
#include <time.h>

static uint64_t started, elapsed;
static uint64_t now(void){
    struct timespec t;
    if(clock_gettime(CLOCK_MONOTONIC_RAW,&t))__builtin_trap();
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
void map_clock_start(void){started=now();}
void map_clock_stop(void){elapsed+=now()-started;}

/* The generated client contains the same final-map and unique-visit checks
   as the profiled host, and returns its digest once for each fresh table. */
#include "checked-client.inc"

int main(int argc,char **argv){
    assert(argc==4);
    size_t n=strtoull(argv[1],0,10),operation=strtoull(argv[2],0,10),reps=strtoull(argv[3],0,10);
    size_t mode=operation%2,policy=operation>=4?2:1,sparse=operation==2||operation==3;
    uint64_t digest=0;
    for(size_t i=0;i<reps;++i)digest+=one_table(n,mode,policy,sparse);
    printf("%"PRIu64" %"PRIu64"\n",digest,elapsed);
}
