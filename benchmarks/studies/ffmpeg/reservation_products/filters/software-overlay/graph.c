/* Registered two-input filter. The pitched frames have separate accountable owners. */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/filters.h"
#include "libavutil/imgutils.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/pixdesc.h"
#include "libavutil/cpu.h"
#include "libavutil/opt.h"

static AVFilterContext *subject;
static int releases[2], allocs[2], sends, downstream;
static uint64_t slice_ns;
static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC,&t);
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
int __real_ff_filter_execute(AVFilterContext *,avfilter_action_func *,void *,int *,int);
int __wrap_ff_filter_execute(AVFilterContext *ctx,avfilter_action_func *fn,void *arg,int *ret,int jobs) {
    if (ctx!=subject) return __real_ff_filter_execute(ctx,fn,arg,ret,jobs);
    uint64_t start=now();
    int rc=__real_ff_filter_execute(ctx,fn,arg,ret,jobs);
    slice_ns+=now()-start;
    return rc;
}
int __real_ff_filter_frame(AVFilterLink *,AVFrame *);
int __wrap_ff_filter_frame(AVFilterLink *ln,AVFrame *f) {
    if (subject && ln==subject->outputs[0]) {
        sends++;
        if (downstream) { av_frame_free(&f); return AVERROR(EIO); }
    }
    return __real_ff_filter_frame(ln,f);
}
typedef struct Owner { int stream; void *base; size_t size; } Owner;
static void release(void *opaque,uint8_t *p) {
    Owner *o=opaque;releases[o->stream]++;munmap(o->base,o->size);free(o);
}
static int rows(const AVFrame *f,int p) {
    const AVPixFmtDescriptor *d=av_pix_fmt_desc_get(f->format);
    return p==1||p==2?AV_CEIL_RSHIFT(f->height,d->log2_chroma_h):f->height;
}
static AVFrame *frame(enum AVPixelFormat fmt,int w,int h,int side,int mode,const char *layout) {
    const AVPixFmtDescriptor *desc=av_pix_fmt_desc_get(fmt);
    const int step=desc->comp[0].depth>8?2:1,max=step==2?1023:255;
    AVFrame *f=av_frame_alloc();f->format=fmt;f->width=w;f->height=h;f->alpha_mode=mode;
    f->sample_aspect_ratio=(AVRational){1,1};f->duration=1;
    av_dict_set(&f->metadata,"owner",side?"foreground":"background",0);
    for (int p=0;p<av_pix_fmt_count_planes(fmt);p++) {
        int width=av_image_get_linesize(fmt,w,p),height=rows(f,p);
        int pitch=width+(strcmp(layout,"tight") && strcmp(layout,"short")?34:0);
        size_t extent=(size_t)(height-1)*pitch+width,pg=sysconf(_SC_PAGESIZE),rounded=(extent+pg-1)/pg*pg;
        Owner *o=malloc(sizeof(*o));*o=(Owner){side,mmap(NULL,rounded+2*pg,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0),rounded+2*pg};
        if (o->base==MAP_FAILED || mprotect(o->base,pg,PROT_NONE) || mprotect((char*)o->base+pg+rounded,pg,PROT_NONE)) exit(7);
        uint8_t *base=(uint8_t*)o->base+pg+rounded-extent;
        f->buf[p]=av_buffer_create(base,extent,release,o,!strcmp(layout,"readonly")&&side==0?AV_BUFFER_FLAG_READONLY:0);
        if (!f->buf[p]) exit(7);
        allocs[side]++;
        f->linesize[p]=(!strcmp(layout,"negative") || (!strcmp(layout,"mixed") && ((side+p)&1)))?-pitch:pitch;
        f->data[p]=base+(f->linesize[p]<0?(size_t)pitch*(height-1):0);
        memset(base,0x6b,extent);
        for (int y=0;y<height;y++) {
            uint8_t *r=f->data[p]+(int64_t)y*f->linesize[p];
            for (int x=0;x<width;x+=step) {
                uint32_t v=(x/step*157u+y*971u+p*173u+side*127u+(x*y>>2))&max;
                if ((x/step+y+side)%11==0) v=0;
                if ((x/step+y+side)%13==0) v=max;
                if (step==2) AV_WN16(r+x,v);else r[x]=v;
            }
        }
        if (!strcmp(layout,"short") && side && p==0) f->buf[p]->size--;
    }
    return f;
}
static uint64_t capture(AVFrame *f,FILE *out) {
    uint64_t sum=0;
    for (int p=0;p<av_pix_fmt_count_planes(f->format);p++)
        for(int y=0;y<rows(f,p);y++) {
            int width=av_image_get_linesize(f->format,f->width,p);
            const uint8_t *r=f->data[p]+(int64_t)y*f->linesize[p];
            if(out)fwrite(r,1,width,out);
            for (int x=0;x<width;x++)sum+=r[x];
        }
    return sum;
}
static AVFilterContext *source(AVFilterGraph *g,const char *name,const char *fmt,int w,int h,int alpha) {
    char spec[180];AVFilterContext *s=NULL;
    snprintf(spec,sizeof(spec),"video_size=%dx%d:pix_fmt=%s:time_base=1/25:pixel_aspect=1/1:alpha_mode=%d",w,h,fmt,alpha);
    if(avfilter_graph_create_filter(&s,avfilter_get_by_name("buffer"),name,spec,NULL,g)<0)exit(3);
    return s;
}
int main(int argc,char **argv) {
    if (argc!=18) return 2;
    const char *mf=argv[1],*sf=argv[2],*opts=argv[3],*layout=argv[8];
    int w=atoi(argv[4]),h=atoi(argv[5]),ow=atoi(argv[6]),oh=atoi(argv[7]);
    int workers=atoi(argv[9]),ma=atoi(argv[10]),sa=atoi(argv[11]),loops=atoi(argv[12]),groups=atoi(argv[13]),keep=atoi(argv[14]);
    downstream=atoi(argv[15]);if(atoi(argv[16])==0)av_force_cpu_flags(0);
    FILE *out=strcmp(argv[17],"-")?fopen(argv[17],"wb"):NULL;
    av_log_set_level(AV_LOG_ERROR);
    AVFilterGraph *g=avfilter_graph_alloc();g->nb_threads=workers;
    AVFilterContext *a=source(g,"main",mf,w,h,ma),*b=source(g,"overlay-input",sf,ow,oh,sa),*sink;
    if(avfilter_graph_create_filter(&subject,avfilter_get_by_name("overlay"),"software",opts,NULL,g)<0 ||
       avfilter_graph_create_filter(&sink,avfilter_get_by_name("buffersink"),"sink",NULL,NULL,g)<0 ||
       avfilter_link(a,0,subject,0)<0||avfilter_link(b,0,subject,1)<0||avfilter_link(subject,0,sink,0)<0||
       avfilter_graph_config(g,NULL)<0)return 3;
    AVFrame *m=frame(av_get_pix_fmt(mf),w,h,0,ma,layout),*s=frame(av_get_pix_fmt(sf),ow,oh,1,sa,layout),*result=av_frame_alloc();
    uint64_t sm=capture(s,NULL),mm=capture(m,NULL);
    int ret=0;
    for(int group=0;group<groups;group++) {
        slice_ns=0;uint64_t start=now(),sum=0;
        for (int i=0;i<loops;i++) {
            m->pts=s->pts=group*loops+i;
            if ((ret=av_buffersrc_add_frame_flags(b,s,AV_BUFFERSRC_FLAG_KEEP_REF))<0 ||
                (ret=av_buffersrc_add_frame_flags(a,m,keep?AV_BUFFERSRC_FLAG_KEEP_REF:0))<0||
                (ret=av_buffersink_get_frame(sink,result))<0)break;
            if(i+1<loops)av_frame_unref(result);
        }
        uint64_t total=now()-start;
        if(ret>=0){
            sum=capture(result,out);
            AVDictionaryEntry *tag=av_dict_get(result->metadata,"owner",NULL,0);
            if (!tag || strcmp(tag->value,"background") || result->duration!=1) return 8;
            av_frame_unref(result);
        }
        printf("group %d %"PRIu64" %"PRIu64" %"PRIu64"\n",group,total,slice_ns,sum);
        if(ret<0)break;
    }
    int held=(capture(s,NULL)==sm) && (!keep||capture(m,NULL)==mm);
    av_frame_free(&m);av_frame_free(&s);av_frame_free(&result);avfilter_graph_free(&g);if(out)fclose(out);
    printf("result %d %d %d %d/%d %d/%d\n",ret,sends,held,releases[0],allocs[0],releases[1],allocs[1]);
    return held && releases[0]==allocs[0] && releases[1]==allocs[1]?0:9;
}
