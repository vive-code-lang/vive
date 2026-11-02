/* Submit three independently owned sources to FFmpeg's registered frame-sync callback. */
#define _GNU_SOURCE
#include <errno.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavutil/cpu.h"
#include <fenv.h>
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/buffer.h"
#include "libavutil/frame.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

static int copying, refuse, denied, copies, clone_only;
static const char *float_case;
static int inactive_planes;
static int under, over, runtime_options;
static uint32_t reference[35];
static int have_reference;
static int released[3];
static uint8_t *mapping[3];
static size_t page;
extern int __real_av_frame_copy_props(AVFrame *, const AVFrame *);
extern AVBufferRef *__real_av_buffer_alloc(size_t);

int __wrap_av_frame_copy_props(AVFrame *dst, const AVFrame *src)
{
    if (!av_frame_get_side_data(src, AV_FRAME_DATA_A53_CC))
        return __real_av_frame_copy_props(dst, src);
    ++copies;
    ++copying;
    int ret = __real_av_frame_copy_props(dst, src);
    --copying;
    return ret;
}
AVBufferRef *__wrap_av_buffer_alloc(size_t n)
{
    if (copying && refuse && n == 13) {
        ++denied;
        return NULL;
    }
    return __real_av_buffer_alloc(n);
}
static void finish(void *opaque, uint8_t *p)
{
    ++released[(intptr_t)opaque];
    if (mapping[(intptr_t)opaque]) munmap(mapping[(intptr_t)opaque],page*3);
    else av_free(p);
}
static uint32_t stimulus(int src, int x, int y, int elem)
{
    int n=(3*x+5*y)%10;
    static const uint32_t fp[3][10]={
        {0x00000000,0x80000000,0x3f800000,0x7f800000,0x7fc12345,0x00800000,0x00000001,0xbf800000,0x7f7fffff,0x3f000000},
        {0x80000000,0x00000000,0x40000000,0x7f800000,0x7fc01111,0x80800000,0x80000001,0x00000000,0xff7fffff,0x3f800000},
        {0x00000000,0x80000000,0x00000000,0x7f000000,0x7fc02222,0x00000000,0x00000000,0xc0000000,0x3f800000,0x00000000}
    };
    if (elem==4 && float_case) {
        static const uint32_t special[5][3]={
            {0x3f800000,0x40000000,0x00000000},
            {0x3f800000,0x7fc01234,0x3f000000},
            {0x3f800000,0x7f800123,0x3f000000},
            {0x7f800000,0x7f800000,0x3f800000},
            {0x7f7fffff,0xff7fffff,0x00000000}
        };
        return special[atoi(float_case)][src];
    }
    if (elem==4) return fp[src][n];
    uint32_t max = elem==1 ? 255 : 65535;
    uint32_t patterns[3][6]={{0,max,max/2,max,17,max-1},{max,0,max,max/2,3,1},{0,1,max,max/2,max-2,max}};
    return patterns[src][n%6];

}
static uint32_t choice(uint32_t s,uint32_t a,uint32_t b,int elem,int maximum)
{
    if (clone_only || inactive_planes) return s;
    int low=(int)a-under,high=(int)b+over;
    int val=(int)s>low?(int)s:low;
    return val<high?val:high;
}
int main(int argc,char **argv)
{
    if(argc!=8)return 2;
    if (getenv("EXPECT_WORDS")) {
        FILE *ref=fopen(getenv("EXPECT_WORDS"),"r");
        if (!ref) return 11;
        for (int i=0;i<35;i++) if (fscanf(ref,"%x",reference+i)!=1) return 12;
        fclose(ref);have_reference=1;
    }
    under=atoi(getenv("UNDER"));
    over=atoi(getenv("OVER"));
    runtime_options=getenv("RUNTIME_OPTIONS")!=NULL;
    if (getenv("SCALAR")) av_force_cpu_flags(0);
    page=sysconf(_SC_PAGESIZE);
    const char *fx=argv[1],*fmt=argv[2];
    int negative=atoi(argv[3]),offset=atoi(argv[4]),hold=atoi(argv[5]);
    refuse=atoi(argv[6]);clone_only=atoi(argv[7]);
    int maximum=!strcmp(fx,"maskedmax"),w=atoi(getenv("CLAMP_WIDTH")),h=5;
    enum AVPixelFormat format=av_get_pix_fmt(fmt);
    const AVPixFmtDescriptor *desc=av_pix_fmt_desc_get(format);
    int elem=(desc->comp[0].depth+7)/8;
    float_case=getenv("MASKED_FLOAT_CASE");
    inactive_planes=getenv("MASKED_ZERO_PLANES")!=NULL;
    int short_source=getenv("MASKED_SHORT_INPUT")?atoi(getenv("MASKED_SHORT_INPUT")):-1;
    int covering=getenv("MASKED_COVERING_REF")!=NULL;
    AVFilterGraph *g=avfilter_graph_alloc();g->nb_threads=float_case?1:3;
    AVFilterContext *src[3],*mix,*sink;
    char spec[120];snprintf(spec,sizeof(spec),"video_size=%dx%d:pix_fmt=%s:time_base=1/25",w,h,fmt);
    for(int i=0;i<3;i++)
        if(avfilter_graph_create_filter(&src[i],avfilter_get_by_name("buffer"),NULL,spec,NULL,g)<0)return 3;
    char options[128];
    snprintf(options,sizeof(options),"planes=%d:undershoot=%d:overshoot=%d%s",inactive_planes?0:15,
             runtime_options?0:under,runtime_options?0:over,clone_only?":enable=0":"");
    if(avfilter_graph_create_filter(&mix,avfilter_get_by_name(fx),NULL,options,NULL,g)<0 ||
       avfilter_graph_create_filter(&sink,avfilter_get_by_name("buffersink"),NULL,NULL,NULL,g)<0)return 4;
    for(int i=0;i<3;i++) if(avfilter_link(src[i],0,mix,i)<0)return 5;
    if(avfilter_link(mix,0,sink,0)<0 || avfilter_graph_config(g,NULL)<0)return 6;
    if (runtime_options) {
        char value[16];
        snprintf(value,sizeof(value),"%d",under);
        if (avfilter_process_command(mix,"undershoot",value,NULL,0,0)<0) return 13;
        snprintf(value,sizeof(value),"%d",over);
        if (avfilter_process_command(mix,"overshoot",value,NULL,0,0)<0) return 14;
    } else {
        int max=(1<<desc->comp[0].depth)-1;
        if (under>max) under=max;
        if (over>max) over=max;
    }
    AVFrame *frames[3]={NULL},*out=av_frame_alloc();
    for(int i=0;i<3;i++){
        int pitch=w*elem+1+2*i,span=(h-1)*pitch+w*elem+offset;
        uint8_t *mem;
        if (getenv("GUARD")) {
            mapping[i]=mmap(NULL,3*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
            if (mapping[i]==MAP_FAILED || mprotect(mapping[i]+page,page,PROT_READ|PROT_WRITE)<0) return 10;
            mem=mapping[i]+2*page-span;
        } else mem=av_mallocz(span);
        frames[i]=av_frame_alloc();AVFrame *f=frames[i];
        f->width=w;f->height=h;f->format=format;f->pts=7;f->duration=1;
        f->buf[0]=av_buffer_create(mem,span,finish,(void *)(intptr_t)i,0);
        f->linesize[0]=(negative&(1<<i))?-pitch:pitch;
        f->data[0]=mem+offset+(f->linesize[0]<0?(h-1)*pitch:0);
        for(int y=0;y<h;y++)for(int x=0;x<w;x++){
            uint8_t *p=f->data[0]+(ptrdiff_t)y*f->linesize[0]+x*elem;
            uint32_t v=stimulus(i,x,y,elem);
            if(elem==1)*p=v;else if(elem==2)AV_WN16(p,v);else AV_WN32(p,v);
        }
        if(!i){
            AVFrameSideData *sd=av_frame_new_side_data(f,AV_FRAME_DATA_A53_CC,13);
            if(!sd)return 7;
            memset(sd->data,0x43,13);
        }
        if(i==short_source) {
            if (covering) f->buf[1]=av_buffer_ref(f->buf[0]);
            f->buf[0]->size--;
        }
        int status=av_buffersrc_add_frame_flags(src[i],f,hold?AV_BUFFERSRC_FLAG_KEEP_REF:0);
        if(status<0)return 8;
    }
    for(int i=0;i<3;i++) if(av_buffersrc_close(src[i],8,0)<0)return 9;
    if (float_case) feclearexcept(FE_ALL_EXCEPT);
    int ret=av_buffersink_get_frame(sink,out),wrong=0;
    int flags=float_case?fetestexcept(FE_ALL_EXCEPT):0;
    if(ret==0){
        for(int y=0;y<h;y++)for(int x=0;x<w;x++){
            const uint8_t *p=out->data[0]+(ptrdiff_t)y*out->linesize[0]+x*elem;
            uint32_t got=elem==1?*p:elem==2?AV_RN16(p):AV_RN32(p);
            uint32_t want=choice(stimulus(0,x,y,elem),stimulus(1,x,y,elem),stimulus(2,x,y,elem),elem,maximum);
            if (have_reference && elem==4 && !clone_only && !inactive_planes) want=reference[y*w+x];
            wrong+=want!=got;
        }
    }
    AVFrame *kept=ret<0?NULL:av_frame_clone(out);
    AVFrameSideData *sd=kept?av_frame_get_side_data(kept,AV_FRAME_DATA_A53_CC):NULL;
    int64_t pts=out->pts;
    for(int i=0;i<3;i++)av_frame_free(&frames[i]);
    av_frame_free(&out);avfilter_graph_free(&g);
    printf("ret=%d pixels_wrong=%d pts=%"PRId64" copies=%d denied=%d kept_side=%zu before=%d,%d,%d",
           ret,wrong,pts,copies,denied,sd?sd->size:0,released[0],released[1],released[2]);
    av_frame_free(&kept);
    printf(" after=%d,%d,%d\n",released[0],released[1],released[2]);
    if (float_case) printf("float_flags=%d\n",flags);
    return wrong || released[0]!=1 || released[1]!=1 || released[2]!=1;
}
