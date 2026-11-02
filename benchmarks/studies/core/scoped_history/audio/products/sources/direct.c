#define _GNU_SOURCE
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <dlfcn.h>
#include <valgrind/callgrind.h>

typedef struct { size_t n; uint8_t *original, *want, *data; } Buffer;
typedef struct {
    size_t buffers, inputs, outputs;
    bool ok;
    Buffer buf[4];
    uint64_t words[13], want[4], outs[4];
} Frame;
typedef bool (*Call)(void *,Frame *);
static bool run_h264_cavlc_apply(void *entry, Frame *f) {
    typedef bool (*Fn)(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t *result);
    return ((Fn)entry)(f->buf[0].data, f->buf[0].n, f->buf[1].data, f->buf[1].n, f->buf[2].data, f->buf[2].n, f->buf[3].data, f->buf[3].n, f->words[0], f->words[1], f->words[2], &f->outs[0]);
}
static bool run_mjpeg_info(void *entry, Frame *f) {
    typedef bool (*Fn)(const uint8_t *p0, size_t n0, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3);
    return ((Fn)entry)(f->buf[0].data, f->buf[0].n, &f->outs[0], &f->outs[1], &f->outs[2], &f->outs[3]);
}
static bool run_mjpeg_decode(void *entry, Frame *f) {
    typedef bool (*Fn)(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t *result0, uint64_t *result1);
    return ((Fn)entry)(f->buf[0].data, f->buf[0].n, f->buf[1].data, f->buf[1].n, &f->outs[0], &f->outs[1]);
}
static bool run_mjpeg_decode_equation(void *entry, Frame *f) {
    typedef bool (*Fn)(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t *result0, uint64_t *result1);
    return ((Fn)entry)(f->buf[0].data, f->buf[0].n, f->buf[1].data, f->buf[1].n, &f->outs[0], &f->outs[1]);
}
static bool run_mjpeg_decode_scalar(void *entry, Frame *f) {
    typedef bool (*Fn)(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t *result0, uint64_t *result1);
    return ((Fn)entry)(f->buf[0].data, f->buf[0].n, f->buf[1].data, f->buf[1].n, &f->outs[0], &f->outs[1]);
}
static bool run_mjpeg_decode_x86(void *entry, Frame *f) {
    typedef bool (*Fn)(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t *result0, uint64_t *result1);
    return ((Fn)entry)(f->buf[0].data, f->buf[0].n, f->buf[1].data, f->buf[1].n, &f->outs[0], &f->outs[1]);
}
static bool run_png_encode_prefix(void *entry, Frame *f) {
    typedef bool (*Fn)(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t *result);
    return ((Fn)entry)(f->buf[0].data, f->buf[0].n, f->buf[1].data, f->buf[1].n, f->words[0], f->words[1], f->words[2], f->words[3], f->words[4], &f->outs[0]);
}
static bool run_probe_wave_meta(void *entry, Frame *f) {
    typedef bool (*Fn)(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t *result0, uint64_t *result1, uint64_t *result2);
    return ((Fn)entry)(f->buf[0].data, f->buf[0].n, f->words[0], &f->outs[0], &f->outs[1], &f->outs[2]);
}
static bool run_swr_fir_s16(void *entry, Frame *f) {
    typedef bool (*Fn)(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t *result0, uint64_t *result1, uint64_t *result2);
    return ((Fn)entry)(f->buf[0].data, f->buf[0].n, f->buf[1].data, f->buf[1].n, f->buf[2].data, f->buf[2].n, f->words[0], f->words[1], f->words[2], f->words[3], f->words[4], f->words[5], f->words[6], f->words[7], f->words[8], f->words[9], f->words[10], &f->outs[0], &f->outs[1], &f->outs[2]);
}
static bool run_swr_fir_integer(void *entry, Frame *f) {
    typedef bool (*Fn)(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t x15, uint64_t *result0, uint64_t *result1, uint64_t *result2);
    return ((Fn)entry)(f->buf[0].data, f->buf[0].n, f->buf[1].data, f->buf[1].n, f->buf[2].data, f->buf[2].n, f->words[0], f->words[1], f->words[2], f->words[3], f->words[4], f->words[5], f->words[6], f->words[7], f->words[8], f->words[9], f->words[10], f->words[11], f->words[12], &f->outs[0], &f->outs[1], &f->outs[2]);
}
static bool run_swr_point(void *entry, Frame *f) {
    typedef bool (*Fn)(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3);
    return ((Fn)entry)(f->buf[0].data, f->buf[0].n, f->buf[1].data, f->buf[1].n, f->words[0], f->words[1], f->words[2], f->words[3], f->words[4], f->words[5], f->words[6], &f->outs[0], &f->outs[1], &f->outs[2], &f->outs[3]);
}
static bool run_wav_info_next(void *entry, Frame *f) {
    typedef bool (*Fn)(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result0, uint64_t *result1, uint64_t *result2);
    return ((Fn)entry)(f->buf[0].data, f->buf[0].n, f->words[0], f->words[1], f->words[2], &f->outs[0], &f->outs[1], &f->outs[2]);
}
static bool run_webp_output_pixels(void *entry, Frame *f) {
    typedef bool (*Fn)(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
    return ((Fn)entry)(f->buf[0].data, f->buf[0].n, f->buf[1].data, f->buf[1].n, f->words[0], f->words[1], f->words[2], &f->outs[0]);
}
static Call pick(const char *name) {
    if (!strcmp(name,"h264_cavlc_apply")) return run_h264_cavlc_apply;
    if (!strcmp(name,"mjpeg_info")) return run_mjpeg_info;
    if (!strcmp(name,"mjpeg_decode")) return run_mjpeg_decode;
    if (!strcmp(name,"mjpeg_decode_equation")) return run_mjpeg_decode_equation;
    if (!strcmp(name,"mjpeg_decode_scalar")) return run_mjpeg_decode_scalar;
    if (!strcmp(name,"mjpeg_decode_x86")) return run_mjpeg_decode_x86;
    if (!strcmp(name,"png_encode_prefix")) return run_png_encode_prefix;
    if (!strcmp(name,"probe_wave_meta")) return run_probe_wave_meta;
    if (!strcmp(name,"swr_fir_s16")) return run_swr_fir_s16;
    if (!strcmp(name,"swr_fir_integer")) return run_swr_fir_integer;
    if (!strcmp(name,"swr_point")) return run_swr_point;
    if (!strcmp(name,"wav_info_next")) return run_wav_info_next;
    if (!strcmp(name,"webp_output_pixels")) return run_webp_output_pixels;
    exit(13);
}
static uint64_t getword(FILE *s) {
    uint64_t w; assert(fread(&w,sizeof w,1,s)==1); return w;
}
static void load(Frame *f, const char *path) {
    FILE *s=fopen(path,"rb"); assert(s);
    f->buffers=getword(s); f->inputs=getword(s); f->outputs=getword(s); f->ok=getword(s);
    assert(f->buffers<=4 && f->inputs<=13 && f->outputs<=4);
    for(size_t i=0;i<f->buffers;i++){
        Buffer *b=f->buf+i; b->n=getword(s);
        b->original=malloc(b->n+1); b->want=malloc(b->n+1); b->data=malloc(b->n+17)+8;
        assert(fread(b->original,1,b->n,s)==b->n && fread(b->want,1,b->n,s)==b->n);
        memset(b->data-8,0xab,8); memset(b->data+b->n,0xcd,8);
    }
    assert(fread(f->words,8,f->inputs,s)==f->inputs && fread(f->want,8,f->outputs,s)==f->outputs);
    assert(fgetc(s)==EOF); fclose(s);
}
static void reset(Frame *f) {
    for(size_t i=0;i<f->buffers;i++) memcpy(f->buf[i].data,f->buf[i].original,f->buf[i].n);
    for(size_t i=0;i<f->outputs;i++) f->outs[i]=0x49c0a15;
}
static void check(const Frame *f) {
    assert(!memcmp(f->outs,f->want,8*f->outputs));
    for(size_t i=0;i<f->buffers;i++) {
        const Buffer *b=f->buf+i; assert(!memcmp(b->data,b->want,b->n));
        for(int j=0;j<8;j++) assert(b->data[j-8]==0xab && b->data[b->n+j]==0xcd);
    }
}
static uint64_t now(clockid_t c) {
    struct timespec t; assert(clock_gettime(c,&t)==0); return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
int main(int argc, char **argv) {
    assert(argc>=6);
    Frame f={0}; load(&f,argv[2]); Call call=pick(argv[1]);
    unsigned long iterations=strtoul(argv[3],NULL,10); int count=argc-5;
    void *entry[3];
    assert(count>=1 && count<=3);
    for(int i=0;i<count;i++){
        void *lib=dlopen(argv[5+i],RTLD_NOW|RTLD_LOCAL); if(!lib){fputs(dlerror(),stderr);return 7;}
        entry[i]=dlsym(lib,"vive_port_entry"); assert(entry[i]);
        reset(&f); assert(call(entry[i],&f)==f.ok); check(&f);
    }
    for(const char *p=argv[4];*p;p++){
        int role=*p-'0'; assert(role>=0 && role<count);
        reset(&f); for(int i=0;i<4;i++) assert(call(entry[role],&f)==f.ok); check(&f);
        reset(&f); unsigned long oks=0;
        uint64_t wall=now(CLOCK_MONOTONIC_RAW),cpu=now(CLOCK_PROCESS_CPUTIME_ID);
        CALLGRIND_START_INSTRUMENTATION;
        for(unsigned long j=0;j<iterations;j++) oks+=call(entry[role],&f);
        CALLGRIND_STOP_INSTRUMENTATION;
        cpu=now(CLOCK_PROCESS_CPUTIME_ID)-cpu; wall=now(CLOCK_MONOTONIC_RAW)-wall;
        assert(oks==iterations*f.ok); check(&f);
        printf("{\"pid\":%d,\"role\":%d,\"iterations\":%lu,\"oks\":%lu,\"cpu\":%lu,\"wall\":%lu}\n",getpid(),role,iterations,oks,cpu,wall);
    }
}
