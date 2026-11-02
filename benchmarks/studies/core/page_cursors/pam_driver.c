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
typedef bool (*Decode)(const uint8_t *,size_t,uint8_t *,size_t,uint64_t *);
static uint64_t clock_ns(clockid_t id) {
    struct timespec t; assert(!clock_gettime(id,&t));return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
int main(int argc,char **argv) {
    assert(argc==4);FILE *f=fopen(argv[1],"rb");assert(f);
    uint64_t dims[2];assert(fread(dims,8,2,f)==2);size_t n=dims[0],m=dims[1];
    uint8_t *packet=malloc(n),*gold=malloc(m),*dst=malloc(16+m);assert(packet&&gold&&dst);
    assert(fread(packet,1,n,f)==n&&fread(gold,1,m,f)==m&&fgetc(f)==EOF);fclose(f);memset(dst,0xa5,m+16);
    void *so=dlopen(argv[2],RTLD_NOW|RTLD_LOCAL);assert(so);
    Decode decode=(Decode)dlsym(so,"vive_pam_decode");assert(decode);
    uint64_t reps=strtoull(argv[3],0,10),length=0;
    uint64_t cpu=clock_ns(CLOCK_PROCESS_CPUTIME_ID),wall=clock_ns(CLOCK_MONOTONIC_RAW);
    for(uint64_t i=0;i<reps;i++) assert(decode(packet,n,dst+8,m,&length));
    wall=clock_ns(CLOCK_MONOTONIC_RAW)-wall;cpu=clock_ns(CLOCK_PROCESS_CPUTIME_ID)-cpu;
    assert(length==m&&!memcmp(dst+8,gold,m));
    for(unsigned i=0;i<8;i++)assert(dst[i]==0xa5&&dst[m+8+i]==0xa5);
    printf("{\"pid\":%d,\"cpu\":%lu,\"wall\":%lu,\"reps\":%lu,\"bytes\":%lu}\n",getpid(),cpu,wall,reps,length);
}
