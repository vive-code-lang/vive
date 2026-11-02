#ifdef VIVE_FILTER_PROOF
#include "frame_proof.h"
#endif
/* Count the application-visible pull from the real registered freeze graph. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/frame.h"
#include "libavutil/dict.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/pixdesc.h"

int main(int argc,char **argv)
{
    if(argc!=5)return 2;
    int w=atoi(argv[1]),h=atoi(argv[2]),share=atoi(argv[4]);
    int fmt=av_get_pix_fmt(argv[3]),wide=av_pix_fmt_desc_get(fmt)->comp[0].depth>8,planes=av_pix_fmt_count_planes(fmt);
    char spec[128];
    snprintf(spec,sizeof(spec),"video_size=%dx%d:pix_fmt=%s:time_base=1/25:frame_rate=25/1",w,h,argv[3]);
    AVFilterGraph *g=avfilter_graph_alloc();g->nb_threads=1;
    AVFilterContext *src,*f,*sink;
    if(avfilter_graph_create_filter(&src,avfilter_get_by_name("buffer"),"in",spec,NULL,g)<0||
       avfilter_graph_create_filter(&f,avfilter_get_by_name("freezedetect"),"freeze","n=0:d=0.08",NULL,g)<0||
       avfilter_graph_create_filter(&sink,avfilter_get_by_name("buffersink"),"out",NULL,NULL,g)<0||
       avfilter_link(src,0,f,0)<0||avfilter_link(f,0,sink,0)<0||avfilter_graph_config(g,NULL)<0)return 3;
    AVFrame *held[12]={0};
    for(int i=0;i<12;i++){
        AVFrame *in=av_frame_alloc(),*out=av_frame_alloc();in->width=w;in->height=h;in->format=fmt;in->pts=i;
        if(av_frame_get_buffer(in,32)<0)return 4;
#ifdef VIVE_FILTER_PROOF
        /* The native stock SAD can inspect row padding on the subsampled planes.
           Give all roles the same zero padding used by the original Callgrind run. */
        for (int p = 0; p < AV_NUM_DATA_POINTERS && in->buf[p]; ++p)
            memset(in->buf[p]->data, 0, in->buf[p]->size);
#endif
        for(int p=0;p<planes;p++)for(int y=0;y<(p?(h+1)/2:h);y++)
            for(int x=0;x<(p?(w+1)/2:w);x++){
                uint8_t *dst=in->data[p]+(ptrdiff_t)y*in->linesize[p]+(wide?2:1)*x;
                int v=(i/4)*31+(x+3*y)%17;if(wide)AV_WN16(dst,v*131);else *dst=v;
            }
        if(av_buffersrc_add_frame_flags(src,in,0)<0)return 5;av_frame_free(&in);
        CALLGRIND_TOGGLE_COLLECT;
        int ret=av_buffersink_get_frame(sink,out);
        CALLGRIND_TOGGLE_COLLECT;
        if(ret<0)return 6;
#ifdef VIVE_FILTER_PROOF
        write_frame(out);
#endif
        AVDictionaryEntry *e=NULL;printf("pts=%"PRId64" ",out->pts);
        while((e=av_dict_iterate(out->metadata,e)))printf("%s=%s;",e->key,e->value);
        printf("ends=%d,%d\n",out->data[0][0],out->data[0][(h-1)*out->linesize[0]+w-1]);
        if(share)held[i]=out;else av_frame_free(&out);
    }
    avfilter_graph_free(&g);for(int i=0;i<12;i++)av_frame_free(&held[i]);return 0;
}
