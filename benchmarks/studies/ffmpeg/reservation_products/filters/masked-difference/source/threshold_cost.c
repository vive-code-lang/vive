/* Drive two owned inputs through the actual public maskedthreshold filter. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/frame.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

static int copying, refused, deny, copies, freed[2];
static uint8_t *maps[2];
static size_t page;
extern int __real_av_frame_copy_props(AVFrame *, const AVFrame *);
extern AVBufferRef *__real_av_buffer_alloc(size_t);
int __wrap_av_frame_copy_props(AVFrame *dst, const AVFrame *src)
{
    if (!av_frame_get_side_data(src, AV_FRAME_DATA_A53_CC))
        return __real_av_frame_copy_props(dst, src);
    copies++;
    copying++;
    int result = __real_av_frame_copy_props(dst, src);
    copying--;
    return result;
}
AVBufferRef *__wrap_av_buffer_alloc(size_t n)
{
    if (copying && deny && n == 13) {
        refused++;
        return NULL;
    }
    return __real_av_buffer_alloc(n);
}
static void release(void *owner, uint8_t *data)
{
    int i = (intptr_t)owner;
    freed[i]++;
    if (maps[i]) munmap(maps[i], 3 * page);
    else av_free(data);
}
static int sample(int i, int x, int y, int max)
{
    int a[] = {0, 1, max, max - 1, 31, max / 2, 99, 3};
    int b[] = {max, 2, 0, max - 1, 32, max / 2 - 1, 93, 2};
    return (i ? b : a)[(x * 5 + y * 3) % 8];
}
static int expected(int a, int b, int t, int mode)
{
    if (!mode) return abs(a - b) <= t ? a : b;
    return b - a <= t ? FFMAX(0, b - t) : a;
}
int main(int argc, char **argv)
{
    if (argc != 9) return 2;
    const char *fmt = argv[1], *kind = argv[7];
    int mode = atoi(argv[2]), cutoff = atoi(argv[3]), negative = atoi(argv[4]);
    int hold = atoi(argv[5]), width = atoi(argv[6]), guard = atoi(argv[8]);
    int disabled = !strcmp(kind,"clone"), inactive = !strcmp(kind,"planes") || !strcmp(kind,"short-unused");
    int short_input = !strncmp(kind,"short-",6) ? (!strcmp(kind,"short-ref") ? 1 : 0) : -1;
    int covered = !strcmp(kind,"short-covered");
    deny = !strcmp(kind,"props");
    page = sysconf(_SC_PAGESIZE);
    enum AVPixelFormat format = av_get_pix_fmt(fmt);
    int bytes = (av_pix_fmt_desc_get(format)->comp[0].depth + 7) / 8;
    int max = bytes == 1 ? 255 : 65535, height = atoi(getenv("HEIGHT"));
    AVFilterGraph *graph = avfilter_graph_alloc();
    graph->nb_threads = 1;
    AVFilterContext *source[2], *mix, *sink;
    char args[128];
    snprintf(args,sizeof(args),"video_size=%dx%d:pix_fmt=%s:time_base=1/25",width,height,fmt);
    for(int i=0;i<2;i++)
        if(avfilter_graph_create_filter(&source[i],avfilter_get_by_name("buffer"),NULL,args,NULL,graph)<0) return 3;
    snprintf(args,sizeof(args),"planes=%d:mode=%d:threshold=%d%s",inactive?0:15,mode,
             strcmp(kind,"runtime")?cutoff:0,disabled?":enable=0":"");
    if(avfilter_graph_create_filter(&mix,avfilter_get_by_name("maskedthreshold"),NULL,args,NULL,graph)<0 ||
       avfilter_graph_create_filter(&sink,avfilter_get_by_name("buffersink"),NULL,NULL,NULL,graph)<0) return 4;
    for(int i=0;i<2;i++) if(avfilter_link(source[i],0,mix,i)<0) return 5;
    if(avfilter_link(mix,0,sink,0)<0 || avfilter_graph_config(graph,NULL)<0) return 6;
    if (!strcmp(kind,"runtime")) {
        snprintf(args,sizeof(args),"%d",cutoff);
        if(avfilter_process_command(mix,"threshold",args,NULL,0,0)<0) return 7;
    }
    AVFrame *frames[2] = {NULL}, *out = av_frame_alloc();
    for(int i=0;i<2;i++) {
        int pitch = (width*bytes+31)&~31, offset = 0;
        size_t length = (height-1)*pitch + width*bytes + offset;
        uint8_t *mem;
        if (guard) {
            maps[i] = mmap(NULL,3*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
            if(maps[i]==MAP_FAILED || mprotect(maps[i]+page,page,PROT_READ|PROT_WRITE)<0) return 8;
            mem = maps[i] + 2*page - length;
        } else mem = av_mallocz(length);
        AVFrame *f = frames[i] = av_frame_alloc();
        f->width=width; f->height=height; f->format=format; f->pts=7; f->duration=1;
        f->buf[0]=av_buffer_create(mem,length,release,(void *)(intptr_t)i,0);
        f->linesize[0]=negative&(1<<i)?-pitch:pitch;
        f->data[0]=mem+offset+(f->linesize[0]<0?(height-1)*pitch:0);
        for(int y=0;y<height;y++) for(int x=0;x<width;x++) {
            uint8_t *p=f->data[0]+(ptrdiff_t)y*f->linesize[0]+x*bytes;
            int v=sample(i,x,y,max);
            if(bytes==1) *p=v; else AV_WN16(p,v);
        }
        if(i==0) {
            AVFrameSideData *sd=av_frame_new_side_data(f,AV_FRAME_DATA_A53_CC,13);
            if(!sd) return 9;
            memset(sd->data,0x63,13);
        }
        if (i==short_input) {
            if (covered) f->buf[1]=av_buffer_ref(f->buf[0]);
            f->buf[0]->size--;
        }
        if(av_buffersrc_add_frame_flags(source[i],f,hold?AV_BUFFERSRC_FLAG_KEEP_REF:0)<0) return 10;
    }
    for(int i=0;i<2;i++) if(av_buffersrc_close(source[i],8,0)<0) return 11;
    int ret=av_buffersink_get_frame(sink,out), wrong=0;
    if(ret==0) for(int y=0;y<height;y++) for(int x=0;x<width;x++) {
        const uint8_t *p=out->data[0]+(ptrdiff_t)y*out->linesize[0]+x*bytes;
        int a=sample(0,x,y,max), b=sample(1,x,y,max);
        int want=disabled?a:inactive?b:expected(a,b,cutoff,mode);
        wrong+=want!=(bytes==1?*p:AV_RN16(p));
    }
    if (ret==0) {
        FILE *wire=fopen(getenv("WIRE"),"wb");
        for (int y=0;y<height;y++) fwrite(out->data[0]+(ptrdiff_t)y*out->linesize[0],1,(size_t)width*bytes,wire);
        fclose(wire);
    }
    AVFrame *kept=ret==0?av_frame_clone(out):NULL;
    AVFrameSideData *sd=kept?av_frame_get_side_data(kept,AV_FRAME_DATA_A53_CC):NULL;
    int64_t pts = out->pts;
    for(int i=0;i<2;i++) av_frame_free(&frames[i]);
    av_frame_free(&out); avfilter_graph_free(&graph);
    printf("ret=%d wrong=%d pts=%"PRId64" copies=%d refused=%d side=%zu before=%d,%d",
           ret,wrong,pts,copies,refused,sd?sd->size:0,freed[0],freed[1]);
    av_frame_free(&kept);
    printf(" after=%d,%d\n",freed[0],freed[1]);
    return wrong || freed[0]!=1 || freed[1]!=1;
}
