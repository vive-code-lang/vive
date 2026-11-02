#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern void *phase_prepare(const uint8_t *,size_t);
extern bool phase_run(const void *,const uint8_t *,size_t,uint64_t,uint8_t *,size_t,uint64_t *);
extern void phase_drop(void *);

static size_t read_hex(const char *hex,uint8_t *bytes) {
    size_t n=hex[0]=='-'?0:strlen(hex)/2;
    for (size_t i=0;i<n;++i) {
        char pair[3]={hex[2*i],hex[2*i+1],0};
        bytes[i]=(uint8_t)strtoul(pair,NULL,16);
    }
    return n;
}
static uint64_t nanos(clockid_t id) {
    struct timespec ts;
    assert(clock_gettime(id,&ts)==0);
    return (uint64_t)ts.tv_sec*UINT64_C(1000000000)+(uint64_t)ts.tv_nsec;
}
int main(int argc,char **argv) {
    assert(argc==4);
    unsigned reps=(unsigned)strtoul(argv[3],NULL,10);
    int mode,deny;uint64_t fork,written=0;
    uint8_t keys[256],ops[512],out[8*(512+1)+2],expected[8*(512+1)];
    char kh[513],ph[1025];
    FILE *f=fopen(argv[1],"r");assert(f);
    assert(fscanf(f,"%d %" SCNu64 " %d %512s %1024s",&mode,&fork,&deny,kh,ph)==5 && deny==-1);
    fclose(f);size_t count=read_hex(kh,keys),steps=read_hex(ph,ops),cap=8*(steps+1);
    f=fopen(argv[2],"rb");assert(f&&fread(expected,1,sizeof expected,f)==cap);fclose(f);
    void *tree=phase_prepare(keys,count);assert(tree);
    memset(out,0xa5,cap+2);
    assert(phase_run(tree,ops,steps,fork,out+1,cap,&written) && written==cap && memcmp(out+1,expected,cap)==0);
    uint64_t t0=nanos(CLOCK_MONOTONIC_RAW), c0=nanos(CLOCK_THREAD_CPUTIME_ID);
    for(unsigned i=0;i<reps;++i) {
        if (!phase_run(tree,ops,steps,fork,out+1,cap,&written)) return 2;
    }
    uint64_t used=nanos(CLOCK_THREAD_CPUTIME_ID)-c0, elapsed=nanos(CLOCK_MONOTONIC_RAW)-t0;
    assert(written==cap && memcmp(out+1,expected,cap)==0 && out[0]==0xa5 && out[cap+1]==0xa5);
    phase_drop(tree);
    printf("%u %zu %" PRIu64 " %" PRIu64 "\n",reps,cap,elapsed,used);
}
