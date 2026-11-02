#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/imgutils.h"
#include "libavutil/pixdesc.h"

int main(int argc, char **argv)
{
    if (argc != 6) return 2;
    enum AVPixelFormat fmt = av_get_pix_fmt(argv[1]);
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(fmt);
    int w = atoi(argv[2]), h = atoi(argv[3]), shared = atoi(argv[5]);
    char spec[160], options[100];
    snprintf(spec, sizeof(spec), "video_size=%dx%d:pix_fmt=%s:time_base=1/25", w, h, argv[1]);
    snprintf(options, sizeof(options), "components=%s", argv[4]);
    AVFilterGraph *g = avfilter_graph_alloc();
    AVFilterContext *source, *filter, *sink;
    g->nb_threads = 1;
    if (avfilter_graph_create_filter(&source, avfilter_get_by_name("buffer"), NULL, spec, NULL, g)<0 ||
        avfilter_graph_create_filter(&filter, avfilter_get_by_name("negate"), NULL,
                                     strcmp(argv[4], "default") ? options : NULL, NULL, g)<0 ||
        avfilter_graph_create_filter(&sink, avfilter_get_by_name("buffersink"), NULL, NULL, NULL, g)<0 ||
        avfilter_link(source,0,filter,0)<0 || avfilter_link(filter,0,sink,0)<0 || avfilter_graph_config(g,NULL)<0) return 3;

    for (int i = 0; i < 2; ++i) {
        AVFrame *in=av_frame_alloc(), *out=av_frame_alloc();
        in->width=w; in->height=h; in->format=fmt; in->pts=i;
        if (av_frame_get_buffer(in,32)<0) return 4;
        uint8_t *start = in->data[0];
        int planes=av_pix_fmt_count_planes(fmt);
        for (int p=0; p<planes; p++) {
            int rows=(p==1 || p==2) ? AV_CEIL_RSHIFT(h,desc->log2_chroma_h) : h;
            int width=av_image_get_linesize(fmt,w,p);
            for (int y=0; y<rows; y++)
                for (int x=0; x<width; x++)
                    in->data[p][y*in->linesize[p]+x] = (13*x+7*y+3*p+47*i)%251;
        }
        if (av_buffersrc_add_frame_flags(source,in,shared?AV_BUFFERSRC_FLAG_KEEP_REF:0)<0 ||
            av_buffersink_get_frame(sink,out)<0) return 5;
        if ((out->data[0] == start) != !shared || out->format != fmt || out->pts != i) return 6;
        for (int p=0; p<planes; p++) {
            int rows=(p==1 || p==2) ? AV_CEIL_RSHIFT(h,desc->log2_chroma_h) : h;
            int width=av_image_get_linesize(fmt,w,p);
            for (int y=0; y<rows; y++)
                if (fwrite(out->data[p]+y*out->linesize[p],1,width,stdout)!=(size_t)width) return 7;
        }
        av_frame_free(&in); av_frame_free(&out);
    }
    avfilter_graph_free(&g);
    return 0;
}
