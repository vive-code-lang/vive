/* Exercise the registered n8.1.1 shuffleframes filter and its AVBuffer ownership. */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/buffer.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

enum { LIMIT = 64 };
static int released[LIMIT], clone_calls, submit_calls, armed, fail_clone, fail_submit;
static int identities[LIMIT];

static void mark(void *tag, uint8_t *data)
{
    released[*(int *)tag]++;
    av_free(data);
}

AVFrame *__real_av_frame_clone(const AVFrame *);
AVFrame *__wrap_av_frame_clone(const AVFrame *f)
{
    if (armed && f && f->opaque && ++clone_calls == fail_clone)
        return NULL;
    return __real_av_frame_clone(f);
}

int __real_ff_filter_frame(AVFilterLink *, AVFrame *);
int __wrap_ff_filter_frame(AVFilterLink *link, AVFrame *f)
{
    if (armed && !strcmp(link->src->filter->name, "shuffleframes") &&
        ++submit_calls == fail_submit) {
        av_frame_free(&f);
        return AVERROR(EIO);
    }
    return __real_ff_filter_frame(link, f);
}

static void show(const char *event, const AVFrame *f)
{
    uint8_t bytes[2048];
    int n = av_image_copy_to_buffer(bytes, sizeof(bytes),
            (const uint8_t *const *)f->data, f->linesize, f->format, f->width, f->height, 1);
    if (n < 0 || !f->opaque) exit(8);
    printf("%s id %d pts %" PRId64 " size %d bytes ", event, *(int *)f->opaque, f->pts, n);
    for (int i=0; i<n; i++) printf("%02x", bytes[i]);
    putchar('\n');
}

static AVFrame *frame(int i, int fmt)
{
    AVFrame *f = av_frame_alloc();
    f->width=8; f->height=6; f->format=fmt;
    f->pts = i == 3 ? AV_NOPTS_VALUE : 3*i-7;
    f->duration = i+1;
    identities[i]=i;
    f->opaque=&identities[i];
    f->opaque_ref=av_buffer_create(av_malloc(1),1,mark,&identities[i],0);
    if (!f->opaque_ref || av_frame_get_buffer(f,32)<0) exit(9);
    const AVPixFmtDescriptor *d=av_pix_fmt_desc_get(fmt);
    for(int p=0;p<av_pix_fmt_count_planes(fmt);p++){
        int h=AV_CEIL_RSHIFT(f->height,(p==1||p==2)?d->log2_chroma_h:0);
        int w=av_image_get_linesize(fmt,f->width,p);
        for(int y=0;y<h;y++)for(int x=0;x<w;x++)f->data[p][y*f->linesize[p]+x]=i*17+9*p+3*x+y;
    }
    return f;
}

int main(int argc, char **argv)
{
    if(argc!=7)return 2;
    const char *mapping=argv[1];int fmt=av_get_pix_fmt(argv[2]);
    int count=atoi(argv[3]),limit=atoi(argv[4]);
    fail_clone=atoi(argv[5]);fail_submit=atoi(argv[6]);
    AVFilterGraph *g=avfilter_graph_alloc();AVFilterContext *src,*s,*sink;
    AVFrame *held[LIMIT]={0};int produced=0,rc=0;
    g->nb_threads=1;av_log_set_level(AV_LOG_QUIET);
    char opts[180];snprintf(opts,sizeof(opts),"video_size=8x6:pix_fmt=%s:time_base=1/25:frame_rate=25/1:pixel_aspect=1/1",argv[2]);
    rc=avfilter_graph_create_filter(&src,avfilter_get_by_name("buffer"),"src",opts,NULL,g);
    if(rc>=0)rc=avfilter_graph_create_filter(&s,avfilter_get_by_name("shuffleframes"),"shuffle",mapping,NULL,g);
    if(rc>=0)rc=avfilter_graph_create_filter(&sink,avfilter_get_by_name("buffersink"),"sink",NULL,NULL,g);
    if(rc>=0)rc=avfilter_link(src,0,s,0);
    if(rc>=0)rc=avfilter_link(s,0,sink,0);
    if(rc>=0)rc=avfilter_graph_config(g,NULL);
    printf("config %d\n",rc);
    if(rc<0){avfilter_graph_free(&g);return 0;}
    for(int i=0;i<count;i++) {
        AVFrame *f=frame(i,fmt);
        rc=av_buffersrc_add_frame_flags(src,f,0);
        av_frame_free(&f);
        printf("feed %d %d\n",i,rc);
        if(rc<0)break;
    }
    rc=av_buffersrc_close(src,3*count+1,0);printf("close %d\n",rc);
    armed=1;
    for(int i=0;i<limit;i++){
        AVFrame *f=av_frame_alloc();rc=av_buffersink_get_frame(sink,f);
        printf("pull %d\n",rc);
        if(rc<0){av_frame_free(&f);break;}
        show("out",f);held[produced++]=f;
    }
    armed=0;
    avfilter_graph_free(&g);
    printf("graph_free clones %d submissions %d released",clone_calls,submit_calls);
    for(int i=0;i<count;i++)printf(" %d",released[i]);
    putchar('\n');
    for(int i=0;i<produced;i++){show("held",held[i]);av_frame_free(&held[i]);}
    printf("end released");
    for(int i=0;i<count;i++)printf(" %d",released[i]);
    putchar('\n');
    return 0;
}
