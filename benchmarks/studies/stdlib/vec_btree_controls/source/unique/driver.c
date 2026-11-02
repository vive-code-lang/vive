#define _POSIX_C_SOURCE 200809L
#include "observe.h"
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
static uint64_t wall_start,cpu_start,wall_total,cpu_total,rounds;
static size_t input_count;
static unsigned input_shape;
static FILE *dump;
static uint64_t stamp(clockid_t clock) {
    struct timespec time;
    assert(clock_gettime(clock,&time)==0);
    return (uint64_t)time.tv_sec*1000000000ull+(uint64_t)time.tv_nsec;
}
void clock_begin(void) {
    cpu_start=stamp(CLOCK_THREAD_CPUTIME_ID);
    wall_start=stamp(CLOCK_MONOTONIC_RAW);
}
void clock_end(void) {
    wall_total+=stamp(CLOCK_MONOTONIC_RAW)-wall_start;
    cpu_total+=stamp(CLOCK_THREAD_CPUTIME_ID)-cpu_start;
    ++rounds;
}
void verify_words(const uint64_t *data,size_t length,uint64_t calls) {
    size_t expected=input_shape==0?input_count:(input_count+3)/4;
    assert(length==expected && calls==(input_count?2*(input_count-1):0));
    for (size_t i=0;i<length;++i) assert(data[i]==i);
    if (dump) {
        uint64_t header[]={length,calls};
        assert(fwrite(header,sizeof(header),1,dump)==1);
        if (length) assert(fwrite(data,sizeof(*data),length,dump)==length);
    }
}
int main(int argc,char **argv) {
    if (argc!=5 && argc!=6) return 2;
    input_count=strtoull(argv[1],NULL,10);
    input_shape=(unsigned)strtoul(argv[2],NULL,10);
    unsigned method=(unsigned)strtoul(argv[3],NULL,10);
    unsigned reps=(unsigned)strtoul(argv[4],NULL,10);
    assert((input_shape==0 && method==1)||(input_shape==2 && method==2));
    if (argc==6) {dump=fopen(argv[5],"wb");assert(dump);}
    compare_one(input_count,input_shape,method);
    if (dump) {assert(fclose(dump)==0);dump=NULL;}
    if (!reps) {
        size_t n=input_shape==0?input_count:(input_count+3)/4;
        uint64_t h=231+(input_count?2*(input_count-1):0);
        for (size_t i=n;i;i--) h=h*33+(i-1);
        assert(stock_entry(input_count,input_shape,method)==h);
        printf("verified %zu words\n",n);
        return 0;
    }
    rounds=wall_total=cpu_total=0;
    for(unsigned i=0;i<reps;++i) compare_one(input_count,input_shape,method);
    assert(rounds==reps && wall_total && cpu_total);
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\n",rounds,wall_total,cpu_total);
}
