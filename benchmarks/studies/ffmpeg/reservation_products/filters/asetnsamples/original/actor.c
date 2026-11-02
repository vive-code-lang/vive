/* Exercise real audio sample splitting, padding, status and held input/output AVFrames. */
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavfilter/audio.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/avfilter_internal.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/filters.h"
#include "libavutil/dict.h"
#include "libavutil/mem.h"
#include "libavutil/samplefmt.h"

static int drops[48], pad_calls, props_calls, take_calls, sends;
static const char *fail;
static int fail_at;

static void destroy(void *unused, uint8_t *tag)
{
    drops[*tag]++;
    av_free(tag);
}

static AVBufferRef *marker(int id)
{
    uint8_t *tag=av_malloc(1);
    *tag=id;
    return av_buffer_create(tag,1,destroy,NULL,0);
}

static int requested(const char *where,int call)
{
    return !strcmp(fail,where) && call==fail_at;
}

AVFrame *asn_get_audio_buffer(AVFilterLink *link,int n)
{
    int id=pad_calls++;
    if (requested("alloc",id)) { printf("pad %d refuse\n",id); return NULL; }
    AVFrame *f=ff_get_audio_buffer(link,n);
    if (!f) return NULL;
    int planar=av_sample_fmt_is_planar(f->format),ch=f->ch_layout.nb_channels;
    int planes=planar?ch:1;
    int len=n*av_get_bytes_per_sample(f->format)*(planar?1:ch);
    for (int p=0;p<planes;p++) memset(f->extended_data[p],0xa5,len);
    f->extended_buf=av_realloc_array(f->extended_buf,f->nb_extended_buf+1,sizeof(*f->extended_buf));
    f->extended_buf[f->nb_extended_buf++]=marker(24+id);
    printf("pad %d %d\n",id,n);
    return f;
}

int asn_copy_props(AVFrame *dst,const AVFrame *src)
{
    int id=props_calls++;
    int r=requested("props",id)?AVERROR(ENOMEM):av_frame_copy_props(dst,src);
    printf("props %d %d\n",id,r);
    return r;
}

int asn_consume_samples(AVFilterLink *link,unsigned lo,unsigned hi,AVFrame **f)
{
    int id=take_calls++;
    int r=requested("empty",id)?0:requested("take",id)?AVERROR(ENOMEM):ff_inlink_consume_samples(link,lo,hi,f);
    printf("take samples %d %d %u %u\n",id,r,lo,hi);
    return r;
}

int asn_consume_frame(AVFilterLink *link,AVFrame **f)
{
    int id=take_calls++;
    int r=requested("empty",id)?0:requested("take",id)?AVERROR(ENOMEM):ff_inlink_consume_frame(link,f);
    printf("take frame %d %d\n",id,r);
    return r;
}

int asn_send_frame(AVFilterLink *link,AVFrame *f)
{
    int id=sends++;
    if (requested("send",id)) {
        av_frame_free(&f);
        printf("send %d %d\n",id,AVERROR(ENOMEM));
        return AVERROR(ENOMEM);
    }
    printf("send %d %d\n",id,f->nb_samples);
    return ff_filter_frame(link,f);
}

static AVFrame *input(int id,int n,enum AVSampleFormat fmt,int channels,int64_t pts)
{
    AVFrame *f=av_frame_alloc();
    int bytes=av_get_bytes_per_sample(fmt),planar=av_sample_fmt_is_planar(fmt);
    int planes=planar?channels:1;
    f->format=fmt;f->sample_rate=8000;f->nb_samples=n;f->pts=pts;f->duration=n;
    av_channel_layout_default(&f->ch_layout,channels);
    if (av_frame_get_buffer(f,0)<0) exit(71);
    f->opaque_ref=marker(id);
    av_dict_set_int(&f->metadata,"ordinal",id,0);
    for (int p=0;p<planes;p++) for (int k=0;k<n*bytes*(planar?1:channels);k++)
        f->extended_data[p][k]=(uint8_t)(7+id*23+p*17+k*3);
    return f;
}

static void frame(const char *label,const AVFrame *f)
{
    int channels=f->ch_layout.nb_channels,planar=av_sample_fmt_is_planar(f->format);
    int planes=planar?channels:1;
    int length=f->nb_samples*av_get_bytes_per_sample(f->format)*(planar?1:channels);
    const AVDictionaryEntry *e=av_dict_get(f->metadata,"ordinal",NULL,0);
    printf("%s %"PRId64" %"PRId64" %d %s",label,f->pts,f->duration,f->nb_samples,e?e->value:"-");
    for(int p=0;p<planes;p++) {
        putchar(' ');
        for(int i=0;i<length;i++) printf("%02x",f->extended_data[p][i]);
    }
    putchar('\n');
}

int main(int argc,char **argv)
{
    if(argc!=11) return 2;
    int n=atoi(argv[1]),pad=atoi(argv[2]),disabled=atoi(argv[3]),channels=atoi(argv[5]);
    int count=atoi(argv[6]),batch=atoi(argv[7]);
    enum AVSampleFormat fmt=av_get_sample_fmt(argv[4]);
    const char *event=argv[8];fail=argv[9];fail_at=atoi(argv[10]);
    int amounts[]={3,5,1,7,2,4,3,1};
    AVFilterGraph *g=avfilter_graph_alloc();
    AVFilterContext *src,*filter,*sink;
    AVFrame *held[12]={0},*outputs[96]={0};
    int fed=0,got=0,closed=0;
    int64_t pts=-3;
    g->nb_threads=1;
    char opt[180],layout[128];
    AVChannelLayout ch;
    av_channel_layout_default(&ch,channels);
    av_channel_layout_describe(&ch,layout,sizeof(layout));
    snprintf(opt,sizeof(opt),"time_base=1/8000:sample_rate=8000:sample_fmt=%s:channel_layout=%s",argv[4],layout);
    int rc=avfilter_graph_create_filter(&src,avfilter_get_by_name("abuffer"),"source",opt,NULL,g);
    const char *timeline = !strcmp(event,"timeline-on") ? ":enable=gte(n,2)" :
                           !strcmp(event,"timeline-alternate") ? ":enable=not(mod(n,2))" : "";
    snprintf(opt,sizeof(opt),"n=%d:p=%d%s",n,pad,timeline);
    if(rc>=0) rc=avfilter_graph_create_filter(&filter,avfilter_get_by_name("asetnsamples"),"group",opt,NULL,g);
    if(rc>=0) rc=avfilter_graph_create_filter(&sink,avfilter_get_by_name("abuffersink"),"sink",NULL,NULL,g);
    if(rc>=0) rc=avfilter_link(src,0,filter,0);
    if(rc>=0) rc=avfilter_link(filter,0,sink,0);
    if(rc>=0) rc=avfilter_graph_config(g,NULL);
    printf("config %d\n",rc);
    if(rc>=0 && (!strcmp(event,"shrink") || !strcmp(event,"expand") || !strncmp(event,"turn-pad-",9))) {
        const char *key=!strncmp(event,"turn-pad-",9)?"p":"n";
        const char *value=!strcmp(event,"shrink")?"2":!strcmp(event,"expand")?"11":!strcmp(event,"turn-pad-on")?"1":"0";
        int status=avfilter_graph_queue_command(g,"group",key,value,0,0);
        printf("queued-command %s %s %d\n",key,value,status);
    }
    if(rc>=0) for(int cycle=0;cycle<56;cycle++) {
        int stop=closed?fed:FFMIN(fed+batch,count);
        while(fed<stop) {
            AVFrame *f=input(fed,amounts[fed],fmt,channels,pts);
            if((fed&1)||fed==0) held[fed]=av_frame_clone(f);
            rc=av_buffersrc_add_frame_flags(src,f,0);
            av_frame_free(&f);
            printf("feed %d %d\n",fed,rc);
            if(rc<0) return 71;
            pts+=amounts[fed++];
        }
        if(cycle==1&&!strcmp(event,"demand") && !ff_outlink_get_status(filter->outputs[0]))
            ff_inlink_request_frame(filter->outputs[0]);
        if(cycle==1&&!strcmp(event,"cancel")) { ff_inlink_set_status(filter->outputs[0],AVERROR(EINVAL));closed=1; }
        if(cycle==1&&!strcmp(event,"input-error")) { ff_avfilter_link_set_in_status(filter->inputs[0],AVERROR(EIO),719);closed=1; }
        if(!closed && fed==count && cycle>=count) { av_buffersrc_close(src,pts,0);closed=1; }
        if (!*timeline) filter->is_disabled=disabled==2?cycle%2:disabled;
        fffilterctx(filter)->ready=0;
        rc=fffilter(filter->filter)->activate(filter);
        printf("activate %d %d %u %d %d %d\n",cycle,rc,fffilterctx(filter)->ready,
               ff_inlink_queued_samples(filter->inputs[0]),ff_outlink_get_status(filter->inputs[0]),ff_outlink_get_status(filter->outputs[0]));
        if(rc==AVERROR(ENOMEM)) break;
        for(;;) {
            AVFrame *f=av_frame_alloc();
            rc=av_buffersink_get_frame_flags(sink,f,AV_BUFFERSINK_FLAG_NO_REQUEST);
            if(rc<0) { av_frame_free(&f); break; }
            frame("output",f);outputs[got++]=f;
        }
        if(rc!=AVERROR(EAGAIN) || (closed && !strcmp(event,"cancel"))) break;
    }
    avfilter_graph_free(&g);
    printf("after");for(int i=0;i<fed;i++) printf(" %d",drops[i]);putchar('\n');
    for(int i=0;i<fed;i++) if(held[i]) { frame("input-held",held[i]);av_frame_free(&held[i]); }
    for(int i=0;i<got;i++) { frame("output-held",outputs[i]);av_frame_free(&outputs[i]); }
    printf("end");for(int i=0;i<fed;i++) printf(" %d",drops[i]);putchar('\n');
    printf("pad-end");for(int i=0;i<pad_calls;i++) printf(" %d",drops[24+i]);putchar('\n');
    printf("calls %d %d %d %d\n",take_calls,pad_calls,props_calls,sends);
    av_channel_layout_uninit(&ch);
    return 0;
}
