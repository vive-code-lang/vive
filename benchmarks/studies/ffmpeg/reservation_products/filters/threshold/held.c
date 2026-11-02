/* Reconstruct the 32 captured input planes of the original eight FFFrameSync callbacks. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/cpu.h"
#include "libavutil/frame.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

static int released[4];
static int copies;
int __real_av_frame_copy_props(AVFrame *dst, const AVFrame *src);
int __wrap_av_frame_copy_props(AVFrame *dst, const AVFrame *src) {
    ++copies;
    return __real_av_frame_copy_props(dst,src);
}
static void release_plane(void *role, uint8_t *data) {
    ++released[(intptr_t)role];
    av_free(data);
}

static unsigned input_value(int role, int x, int y, unsigned maximum) {
    const unsigned first[] = {0,31,maximum/2,87,maximum-1,maximum,1,2};
    const unsigned limits[] = {0,9,maximum/2,0,maximum,maximum-1,2,3};
    const int index = (x+7*y)&7;
    const unsigned low = 3+(7*x+5*y)%67;
    if (role==0) return first[index];
    if (role==1) return limits[index];
    return role==2 ? low : maximum-low;
}

int main(int argc,char **argv) {
    if (argc!=7) return 2;
    const int w=atoi(argv[2]), h=atoi(argv[3]), negative=atoi(argv[4]), keep=atoi(argv[5]);
    const int fmt=av_get_pix_fmt(argv[1]), step=fmt==AV_PIX_FMT_GRAY8?1:2;
    const unsigned maximum=step==1?255:65535;
    const int legacy = !strcmp(argv[6],"legacy-scalar");
    if (legacy || !strcmp(argv[6],"scalar")) av_force_cpu_flags(0);
    AVFilterGraph *graph=avfilter_graph_alloc(); graph->nb_threads=1;
    AVFilterContext *source[4], *subject, *sink;
    char options[128];
    snprintf(options,sizeof(options),"video_size=%dx%d:pix_fmt=%s:time_base=1/25",w,h,argv[1]);
    if (avfilter_graph_create_filter(&subject,avfilter_get_by_name("threshold"),NULL,NULL,NULL,graph)<0 ||
        avfilter_graph_create_filter(&sink,avfilter_get_by_name("buffersink"),NULL,NULL,NULL,graph)<0) return 3;
    for (int i=0;i<4;++i)
        if (avfilter_graph_create_filter(&source[i],avfilter_get_by_name("buffer"),NULL,options,NULL,graph)<0 ||
            avfilter_link(source[i],0,subject,i)<0) return 4;
    if (avfilter_link(subject,0,sink,0)<0 || avfilter_graph_config(graph,NULL)<0) return 5;
    AVFrame *in[4];
    uint8_t *saved[4]={0}, *first[4]={0};
    int byte_stride[4]={0}, wrong=0;
    for (int i=0;i<4;++i) {
        in[i]=av_frame_alloc();
        const int pitch=w*step+1+2*i, span=(h-1)*pitch+w*step+1;
        uint8_t *buffer=av_mallocz(span);
        in[i]->format=fmt; in[i]->width=w; in[i]->height=h; in[i]->pts=7; in[i]->duration=1;
        in[i]->buf[0]=av_buffer_create(buffer,span,release_plane,(void *)(intptr_t)i,0);
        in[i]->linesize[0]=(negative>>i)&1 ? -pitch : pitch;
        in[i]->data[0]=buffer+1+(in[i]->linesize[0]<0?(h-1)*pitch:0);
        if (i==0) memset(av_frame_new_side_data(in[i],AV_FRAME_DATA_A53_CC,13)->data,'c',13);
        for (int y=0;y<h;++y) for (int x=0;x<w;++x) {
            uint8_t *dst=in[i]->data[0]+(ptrdiff_t)y*in[i]->linesize[0]+x*step;
            unsigned value=input_value(i,x,y,maximum);
            if (step==1) *dst=value; else AV_WL16(dst,value);
        }
        if (legacy) {
            saved[i]=av_memdup(buffer,span);
            first[i]=saved[i]+(in[i]->data[0]-buffer);
            byte_stride[i]=(in[i]->linesize[0]/2)*2;
        }
        if (av_buffersrc_add_frame_flags(source[i],in[i],keep?AV_BUFFERSRC_FLAG_KEEP_REF:0)<0) return 6;
    }
    AVFrame *out=av_frame_alloc();
    if (av_buffersink_get_frame(sink,out)<0 || out->pts!=7 || copies!=1) return 7;
    AVFrameSideData *side=av_frame_get_side_data(out,AV_FRAME_DATA_A53_CC);
    if (!side || side->size!=13 || memcmp(side->data,"ccccccccccccc",13)) return 8;
    for (int y=0;y<h;++y) {
        const uint8_t *row=out->data[0]+(ptrdiff_t)y*out->linesize[0];
        for (int x=0;x<w;++x) {
            unsigned low=input_value(2,x,y,maximum);
            unsigned expected=input_value(0,x,y,maximum)<=input_value(1,x,y,maximum)?low:maximum-low;
            const unsigned got=step==1?row[x]:AV_RL16(row+2*x);
            if (legacy) {
                /* Original threshold16 increments uint16_t pointers by byte_stride / 2. */
                unsigned lane[4];
                for (int k=0;k<4;++k) lane[k]=AV_RL16(first[k]+(ptrdiff_t)y*byte_stride[k]+2*x);
                wrong+=got!=expected;
                expected=lane[0]<=lane[1]?lane[2]:lane[3];
            }
            if (got!=expected) return 9;
        }
        if (fwrite(row,1,w*step,stdout)!=(size_t)w*step) return 10;
    }
    av_frame_free(&out); avfilter_graph_free(&graph);
    for (int i=0;i<4;++i) {
        av_frame_free(&in[i]); av_free(saved[i]);
        if (released[i]!=1) return 11;
    }
    if (legacy) { fprintf(stderr,"upstream odd-stride mismatches=%d\n",wrong); if (!wrong) return 12; }
    return 0;
}
