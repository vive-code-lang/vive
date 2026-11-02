/* Exercise the public AVCodec streams with bounded application-owned buffers. */
#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>
#include "libavcodec/avcodec.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

static size_t seeded_size;
static unsigned seed;
void *__real_av_malloc(size_t);
void *__wrap_av_malloc(size_t n) {
    void *mem = __real_av_malloc(n);
    if (mem && seeded_size && n == seeded_size) memset(mem,seed,n);
    return mem;
}

struct Owner { uint8_t *map; size_t total; int released; };
static void release(void *opaque, uint8_t *data) {
    struct Owner *o = opaque;
    o->released++;
    munmap(o->map, o->total);
}
static AVBufferRef *guarded(size_t n, struct Owner *owner) {
    size_t page = sysconf(_SC_PAGESIZE), span = (n+page-1)/page*page;
    owner->total = span + page;
    owner->map = mmap(NULL,owner->total,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (owner->map == MAP_FAILED || mprotect(owner->map+span,page,PROT_NONE)) return NULL;
    return av_buffer_create(owner->map+span-n,n,release,owner,0);
}
static uint64_t nanos(clockid_t id) {
    struct timespec t; clock_gettime(id,&t);
    return (uint64_t)t.tv_sec*1000000000 + t.tv_nsec;
}
static uint8_t *slurp(const char *path, size_t *size) {
    FILE *f=fopen(path,"rb");
    if (!f) return NULL;
    fseek(f,0,SEEK_END); long n=ftell(f); rewind(f);
    uint8_t *d = av_malloc(n + AV_INPUT_BUFFER_PADDING_SIZE);
    if (n < 0 || !d || fread(d,1,n,f)!=(size_t)n) { fclose(f); return NULL; }
    fclose(f); memset(d+n,0,AV_INPUT_BUFFER_PADDING_SIZE); *size=n; return d;
}
static int encode(char **a) {
    /* fmt width height signed-extra storage-fill repeats output */
    enum AVPixelFormat fmt = av_get_pix_fmt(a[0]);
    int w=atoi(a[1]), h=atoi(a[2]), extra=atoi(a[3]), pad=atoi(a[4]), reps=atoi(a[5]);
    const AVCodec *codec=avcodec_find_encoder(AV_CODEC_ID_PCX);
    AVCodecContext *ctx=avcodec_alloc_context3(codec);
    ctx->width=w; ctx->height=h; ctx->pix_fmt=fmt; ctx->time_base=(AVRational){1,25};
    ctx->sample_aspect_ratio=(AVRational){3,2}; ctx->thread_count=1;
    int opened=avcodec_open2(ctx,codec,NULL);
    if (opened<0) {printf("open %d\n",opened); avcodec_free_context(&ctx); return 0;}
    AVFrame *frame=av_frame_alloc(); AVPacket *pkt=av_packet_alloc(), *kept=NULL;
    frame->format=fmt; frame->width=w; frame->height=h;
    int planes=fmt==AV_PIX_FMT_RGB24?3:1;
    int aw=fmt==AV_PIX_FMT_MONOBLACK?(w+7)/8:w;
    int active=aw*planes, pitch=active+abs(extra);
    struct Owner owners[2]={{0}};
    frame->buf[0]=guarded((size_t)pitch*h,&owners[0]);
    if (!frame->buf[0]) return 2;
    uint8_t *bottom=frame->buf[0]->data;
    memset(bottom,pad,(size_t)pitch*h);
    frame->linesize[0]=extra<0?-pitch:pitch;
    frame->data[0]=extra<0?bottom+(size_t)pitch*(h-1):bottom;
    for (int y=0;y<h;y++) {
        uint8_t *row=frame->data[0]+(int64_t)y*frame->linesize[0];
        for (int x=0;x<active;x++) {
            unsigned xx=(unsigned)x/planes, p=(unsigned)x%planes;
            row[x] = (xx%199 < 66 ? 211+p : (xx*17+y*29+p*57)) & 255;
        }
    }
    if (fmt==AV_PIX_FMT_PAL8) {
        frame->buf[1]=guarded(1024,&owners[1]);
        if (!frame->buf[1]) return 2;
        frame->data[1]=frame->buf[1]->data;
        for (unsigned i=0;i<256;i++) {
            uint32_t rgb=0xff000000|((i*3&255)<<16)|((i*7&255)<<8)|(i*11&255);
            memcpy(frame->data[1]+4*i,&rgb,4);
        }
    }
    int sent=0,got=-1; uint64_t start=nanos(CLOCK_MONOTONIC_RAW), cpu=nanos(CLOCK_PROCESS_CPUTIME_ID), aggregate=0;
    for (int i=0;i<reps;i++) {
        frame->pts=i;
        sent=avcodec_send_frame(ctx,frame);
        got=sent<0?sent:avcodec_receive_packet(ctx,pkt);
        if (got<0) break;
        aggregate+=pkt->size;
        if (i==reps-1) kept=av_packet_clone(pkt);
        av_packet_unref(pkt);
    }
    uint64_t elapsed=nanos(CLOCK_MONOTONIC_RAW)-start;
    cpu=nanos(CLOCK_PROCESS_CPUTIME_ID)-cpu;
    av_frame_free(&frame); av_packet_free(&pkt); avcodec_free_context(&ctx);
    if (kept) {
        FILE *f=fopen(a[6],"wb"); if (!f) return 2;
        if (fwrite(kept->data,1,kept->size,f)!=(size_t)kept->size) return 2;
        fclose(f);
    }
    printf("encode %d %d %d %d %d %"PRIu64" %"PRIu64" %"PRIu64"\n",sent,got,kept?kept->size:0,
           owners[0].released,owners[1].released,aggregate,elapsed,cpu);
    av_packet_free(&kept);
    return 0;
}

static int decode(char **a) {
    /* packet seed fill-size explode repetitions output */
    size_t bytes=0;
    uint8_t *input=slurp(a[0],&bytes);
    if (!input) return 2;
    int reps=atoi(a[4]);
    const AVCodec *codec=avcodec_find_decoder(AV_CODEC_ID_PCX);
    AVCodecContext *ctx=avcodec_alloc_context3(codec);
    ctx->thread_count=1;
    if (atoi(a[3])) ctx->err_recognition=AV_EF_EXPLODE;
    if (avcodec_open2(ctx,codec,NULL)<0) return 2;
    AVPacket *packet=av_packet_alloc(); AVFrame *frame=av_frame_alloc(),*kept=NULL;
    if (av_packet_from_data(packet,input,bytes)<0) return 2;
    int sent=0,got=-1; uint64_t aggregate=0,start=nanos(CLOCK_MONOTONIC_RAW),cpu=nanos(CLOCK_PROCESS_CPUTIME_ID);
    seeded_size=strtoull(a[2],NULL,10); seed=atoi(a[1]);
    for (int i=0;i<reps;i++) {
        packet->pts=i;
        sent=avcodec_send_packet(ctx,packet);
        got=sent<0?sent:avcodec_receive_frame(ctx,frame);
        if (got<0) break;
        aggregate+=(uint64_t)frame->width*frame->height;
        if (i==reps-1) kept=av_frame_clone(frame);
        av_frame_unref(frame);
    }
    uint64_t elapsed=nanos(CLOCK_MONOTONIC_RAW)-start;
    cpu=nanos(CLOCK_PROCESS_CPUTIME_ID)-cpu;
    av_packet_free(&packet); av_frame_free(&frame); avcodec_free_context(&ctx);
    if (!kept) {
        printf("decode %d %d 0 0 none 0 0 0 %"PRIu64" %"PRIu64" %"PRIu64"\n",sent,got,aggregate,elapsed,cpu);
        return 0;
    }
    int active=kept->width*(kept->format==AV_PIX_FMT_RGB24?3:1);
    FILE *f=fopen(a[5],"wb"); if (!f) return 2;
    for (int y=0;y<kept->height;y++)
        if (fwrite(kept->data[0]+(int64_t)y*kept->linesize[0],1,active,f)!=(size_t)active) return 2;
    if (kept->format==AV_PIX_FMT_PAL8 && fwrite(kept->data[1],1,1024,f)!=1024) return 2;
    fclose(f);
    printf("decode %d %d %d %d %s %d %d %d %"PRIu64" %"PRIu64" %"PRIu64"\n",sent,got,kept->width,kept->height,
           av_get_pix_fmt_name(kept->format),kept->sample_aspect_ratio.num,kept->sample_aspect_ratio.den,
           kept->pict_type,aggregate,elapsed,cpu);
    av_frame_free(&kept);
    return 0;
}
int main(int argc,char **argv) {
    struct rlimit limit={0,0}; setrlimit(RLIMIT_CORE,&limit);
    av_log_set_level(AV_LOG_ERROR);
    if (argc==9 && !strcmp(argv[1],"encode")) return encode(argv+2);
    if (argc==8 && !strcmp(argv[1],"decode")) return decode(argv+2);
    return 2;
}
