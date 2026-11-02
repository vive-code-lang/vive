#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <dlfcn.h>
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <valgrind/callgrind.h>

typedef struct { size_t n; uint8_t *bytes; } Bytes;
typedef bool (*DecodeWebp)(const void *,size_t,void *,size_t,uint64_t *);
typedef bool (*Gray)(const void *,size_t,void *,size_t,void *,size_t,void *,size_t,
                    void *,size_t,void *,size_t,void *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
typedef struct {
    int gray, encode;
    size_t frames, w, h, gop;
    Bytes *input, *expected, tmp, work[5];
    union { Gray gray; DecodeWebp webp; } entry;
} Run;
static Bytes buffer(size_t n) { return (Bytes){n,calloc(n?n:1,1)}; }
static uint64_t word(FILE *file) { uint64_t v; assert(fread(&v,sizeof v,1,file)==1); return v; }
static Bytes readbytes(FILE *file) { Bytes b=buffer(word(file)); assert(fread(b.bytes,1,b.n,file)==b.n);return b; }
static uint64_t ns(clockid_t clock) { struct timespec t; assert(clock_gettime(clock,&t)==0);return (uint64_t)t.tv_sec*1000000000+t.tv_nsec; }
static void call(Run *r,int check) {
    for(size_t i=0;i<r->frames;++i) {
        Bytes in=r->input[i]; uint64_t n=0;
        bool ok;
        if(r->gray) {
            Bytes *w=r->work;
            ok=r->entry.gray(in.bytes,in.n,r->tmp.bytes,r->tmp.n,w[0].bytes,w[0].n,w[1].bytes,w[1].n,
                w[2].bytes,w[2].n,w[3].bytes,w[3].n,w[4].bytes,w[4].n,r->w,r->h,
                r->encode ? i%r->gop==0 : i!=0,&n);
            if(!r->encode) n=r->tmp.n;
        } else ok=r->entry.webp(in.bytes,in.n,r->tmp.bytes,r->tmp.n,&n);
        assert(ok);
        if(check) assert(n==r->expected[i].n && !memcmp(r->tmp.bytes,r->expected[i].bytes,n));
    }
}
int main(int argc,char **argv) {
    assert(argc==5); Run r={0}; r.gray=strcmp(argv[1],"webp")!=0;r.encode=!strcmp(argv[1],"encode");
    FILE *file=fopen(argv[2],"rb"); assert(file);
    r.frames=word(file);r.w=word(file);r.h=word(file);r.gop=word(file);
    r.input=calloc(r.frames,sizeof(Bytes));r.expected=calloc(r.frames,sizeof(Bytes));
    for(size_t i=0;i<r.frames;++i) {r.input[i]=readbytes(file);r.expected[i]=readbytes(file);}
    assert(fgetc(file)==EOF); fclose(file);
    r.tmp=buffer(r.gray?(r.encode?r.w*r.h*4+64:r.w*r.h):r.expected[0].n);
    if(r.gray) {size_t scratch[5]={(r.w+2)*2,(r.w+2)*2,r.w*2,2560,5328};for(int i=0;i<5;++i)r.work[i]=buffer(scratch[i]);}
    void *lib=dlopen(argv[3],RTLD_NOW|RTLD_LOCAL);assert(lib);
    if(r.gray)r.entry.gray=(Gray)dlsym(lib,r.encode?"vive_ffv1_gray_encode":"vive_ffv1_gray_decode");
    else r.entry.webp=(DecodeWebp)dlsym(lib,"webp_decode_rgba");
    assert(r.gray ? r.entry.gray!=NULL : r.entry.webp!=NULL);
    int loops=atoi(argv[4]);call(&r,1);call(&r,1);
    uint64_t t=ns(CLOCK_MONOTONIC),cpu=ns(CLOCK_PROCESS_CPUTIME_ID);
    CALLGRIND_START_INSTRUMENTATION;
    for(int n=0;n<loops;++n)call(&r,0);
    CALLGRIND_STOP_INSTRUMENTATION;
    cpu=ns(CLOCK_PROCESS_CPUTIME_ID)-cpu;t=ns(CLOCK_MONOTONIC)-t;
    call(&r,1);printf("{\"cpu\":%llu,\"wall\":%llu,\"pid\":%ld,\"iterations\":%d,\"frames\":%zu}\n",
        (unsigned long long)cpu,(unsigned long long)t,(long)getpid(),loops,r.frames);
    return 0;
}

