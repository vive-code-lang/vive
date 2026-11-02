#define _GNU_SOURCE
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <unistd.h>
#include <string.h>
#include <time.h>
#include <dlfcn.h>
#ifdef VIVE_PAGE_CALLGRIND
#include <valgrind/callgrind.h>
#endif
typedef bool (*Transform)(const uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,
                          uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
static uint64_t now(clockid_t id) {
    struct timespec t; assert(!clock_gettime(id,&t)); return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
static void read_bytes(FILE *in, uint8_t *out, size_t n) {assert(fread(out,1,n,in)==n);}
int main(int argc,char **argv) {
    assert(argc==4 || argc==5);FILE *in=fopen(argv[1],"rb");assert(in);
    uint64_t p[9];assert(fread(p,sizeof *p,9,in)==9);
    size_t s=p[0],d=p[1],t=p[2];uint8_t *src=malloc(s+16),*dest=malloc(d+16),*tags=malloc(t+16);
    uint8_t *gold=malloc(d+t+1);memset(src,0x9d,s+16);memset(dest,0xab,d+16);memset(tags,0xab,t+16);
    read_bytes(in,src+8,s);read_bytes(in,gold,d+t);assert(fgetc(in)==EOF);fclose(in);
    void *lib=dlopen(argv[3],RTLD_NOW|RTLD_LOCAL);if(!lib){fputs(dlerror(),stderr);return 2;}
    Transform transform=(Transform)dlsym(lib,argc==5 ? argv[4] : "vive_copy_page");assert(transform);
    uint64_t reps=strtoull(argv[2],0,10),accept=0,wall=now(CLOCK_MONOTONIC_RAW),cpu=now(CLOCK_PROCESS_CPUTIME_ID);
    #ifdef VIVE_PAGE_CALLGRIND
    CALLGRIND_START_INSTRUMENTATION;
    CALLGRIND_ZERO_STATS;
    #endif
    for(uint64_t r=0;r<reps;r++)accept+=transform(src+8,s,dest+8,d,tags+8,t,p[3],p[4],p[5],p[6],p[7]);
    #ifdef VIVE_PAGE_CALLGRIND
    CALLGRIND_DUMP_STATS_AT("mixed endian page conversions");
    CALLGRIND_STOP_INSTRUMENTATION;
    #endif
    cpu=now(CLOCK_PROCESS_CPUTIME_ID)-cpu;wall=now(CLOCK_MONOTONIC_RAW)-wall;
    assert(accept==p[8]*reps&&!memcmp(dest+8,gold,d)&&!memcmp(tags+8,gold+d,t));
    for(unsigned i=0;i<8;i++)assert(src[i]==0x9d&&src[s+8+i]==0x9d&&dest[i]==0xab&&dest[d+8+i]==0xab&&tags[i]==0xab&&tags[t+8+i]==0xab);
    printf("{\"pid\":%d,\"cpu\":%lu,\"wall\":%lu,\"reps\":%lu,\"accept\":%lu}\n",getpid(),cpu,wall,reps,accept);
}
