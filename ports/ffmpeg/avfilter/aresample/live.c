/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The caller retains inputs and inspects the registered filter's SWR child. */
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/downmix_info.h"
#include "libavutil/intfloat.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include "libswresample/swresample.h"

enum Clock { VALID, MISSING, NEGATIVE, MIXED };
typedef struct {
    const char *name, *in_layout, *out_layout;
    int in_rate, out_rate;
    enum AVSampleFormat format;
    enum Clock clock;
    enum AVDownmixType downmix;
} Case;

static const Case cases[] = {
    { "identity", "stereo", "stereo", 48000, 48000, AV_SAMPLE_FMT_S16P, VALID, AV_DOWNMIX_TYPE_LORO },
    { "downmix", "5.1", "stereo", 48000, 32000, AV_SAMPLE_FMT_FLTP, NEGATIVE, AV_DOWNMIX_TYPE_LTRT },
    { "no-pts", "5.1", "stereo", 44100, 48000, AV_SAMPLE_FMT_S32, MISSING, AV_DOWNMIX_TYPE_DPLII },
    { "mixed-pts", "mono", "mono", 11025, 96000, AV_SAMPLE_FMT_DBLP, MIXED, AV_DOWNMIX_TYPE_UNKNOWN },
};

typedef struct {
    AVFilterGraph *graph;
    AVFilterContext *src, *filter, *sink;
    AVChannelLayout in, out;
    int frames, samples, tagged;
    AVFrame *held_input, *held_output;
    AVBufferRef *saved_plane;
} Graph;

static int attach_link(AVFilterContext *src, enum AVDownmixType kind)
{
    AVBufferSrcParameters *p = av_buffersrc_parameters_alloc();
    if (!p) return AVERROR(ENOMEM);
    AVFrameSideData *s = av_frame_side_data_new(&p->side_data, &p->nb_side_data,
                                               AV_FRAME_DATA_DOWNMIX_INFO, sizeof(AVDownmixInfo), 0);
    AVFrameSideData *encoding = av_frame_side_data_new(&p->side_data, &p->nb_side_data,
        AV_FRAME_DATA_MATRIXENCODING, sizeof(enum AVMatrixEncoding), 0);
    int rc = AVERROR(ENOMEM);
    if (s && encoding) {
        const enum AVMatrixEncoding matrix = AV_MATRIX_ENCODING_DOLBY;
        const AVDownmixInfo info = {
            .preferred_downmix_type = kind, .center_mix_level = .25, .surround_mix_level = .375,
            .center_mix_level_ltrt = .625, .surround_mix_level_ltrt = .75, .lfe_mix_level = .125
        };
        memcpy(s->data, &info, sizeof(info));
        memcpy(encoding->data, &matrix, sizeof(matrix));
        rc = av_buffersrc_parameters_set(src, p);
    }
    av_frame_side_data_free(&p->side_data, &p->nb_side_data);
    av_free(p);
    return rc;
}

static int open_graph(Graph *g, const Case *c)
{
    char args[128];
    g->graph = avfilter_graph_alloc();
    if (!g->graph || av_channel_layout_from_string(&g->in, c->in_layout) < 0 ||
        av_channel_layout_from_string(&g->out, c->out_layout) < 0) return -1;
    g->graph->nb_threads = 1;
    snprintf(args,sizeof(args),"sample_rate=%d:sample_fmt=s16p:channel_layout=%s:time_base=1/90000",
             c->in_rate,c->in_layout);
    if (avfilter_graph_create_filter(&g->src,avfilter_get_by_name("abuffer"),NULL,args,NULL,g->graph) < 0 ||
        attach_link(g->src,c->downmix) < 0) return -1;
    snprintf(args,sizeof(args),"sample_rate=%d:osf=%s:ochl=%s",
             c->out_rate,av_get_sample_fmt_name(c->format),c->out_layout);
    if (avfilter_graph_create_filter(&g->filter,avfilter_get_by_name("aresample"),NULL,args,NULL,g->graph) < 0 ||
        avfilter_graph_create_filter(&g->sink,avfilter_get_by_name("abuffersink"),NULL,NULL,NULL,g->graph) < 0 ||
        avfilter_link(g->src,0,g->filter,0) < 0 || avfilter_link(g->filter,0,g->sink,0) < 0)
        return -1;
    return avfilter_graph_config(g->graph,NULL);
}

static int inspect(Graph *g, const Case *c)
{
    void *obj = g->filter->priv, *iter = NULL, *owner = NULL;
    const AVClass *child_class = av_opt_child_class_iterate(*(const AVClass **)obj,&iter);
    void *child = av_opt_child_next(obj,NULL);
    int64_t rate, matrix;
    double center, surround, lfe;
    enum AVSampleFormat format;
    AVChannelLayout layout = {0};
    int nsd;
    const AVFrameSideData *const *sd = av_buffersink_get_side_data(g->sink,&nsd);
    AVFilterLink *input = g->filter->inputs[0];
    const AVFrameSideData *link_matrix = av_frame_side_data_get_c(sd,nsd,AV_FRAME_DATA_MATRIXENCODING);
    if (!child || child_class != swr_get_class() || *(const AVClass **)child != child_class ||
        av_opt_child_next(obj,child) || av_opt_child_class_iterate(*(const AVClass **)obj,&iter) ||
        !av_opt_find2(obj,"osr",NULL,0,AV_OPT_SEARCH_CHILDREN,&owner) || owner != child ||
        av_opt_get_int(child,"osr",0,&rate) < 0 || av_opt_get_sample_fmt(child,"osf",0,&format) < 0 ||
        av_opt_get_chlayout(child,"ochl",0,&layout) < 0 || av_opt_get_int(child,"matrix_encoding",0,&matrix) < 0 ||
        av_opt_get_double(child,"clev",0,&center) < 0 || av_opt_get_double(child,"slev",0,&surround) < 0 ||
        av_opt_get_double(child,"lfe_mix_level",0,&lfe) < 0)
        return -1;
    const int expected_matrix = c->downmix == AV_DOWNMIX_TYPE_LTRT ? AV_MATRIX_ENCODING_DOLBY :
                                c->downmix == AV_DOWNMIX_TYPE_DPLII ? AV_MATRIX_ENCODING_DPLII : AV_MATRIX_ENCODING_NONE;
    const int surround_mode = expected_matrix != AV_MATRIX_ENCODING_NONE;
    const int ok = rate == c->out_rate && format == c->format && !av_channel_layout_compare(&layout,&g->out) &&
        matrix == expected_matrix && center == (surround_mode ? .625 : .25) &&
        surround == (surround_mode ? .75 : .375) && lfe == .125 &&
        av_frame_side_data_get(input->side_data,input->nb_side_data,AV_FRAME_DATA_DOWNMIX_INFO) &&
        av_frame_side_data_get(input->side_data,input->nb_side_data,AV_FRAME_DATA_MATRIXENCODING) &&
        (!link_matrix || (link_matrix->size == sizeof(enum AVMatrixEncoding) &&
         *(enum AVMatrixEncoding *)link_matrix->data == AV_MATRIX_ENCODING_DOLBY)) &&
        !av_frame_side_data_get_c(sd,nsd,AV_FRAME_DATA_DOWNMIX_INFO);
    av_channel_layout_uninit(&layout);
    AVRational tb = av_buffersink_get_time_base(g->sink);
    printf("%s child=%s rate=%"PRId64" format=%s matrix=%"PRId64" mix=%a,%a,%a link_matrix=%d clock=%d/%d\n",
           c->name,child_class->class_name,rate,av_get_sample_fmt_name(format),matrix,center,surround,lfe,
           !!link_matrix,tb.num,tb.den);
    return ok ? 0 : -1;
}

static int16_t sample(int position, int channel)
{
    return (int16_t)((position * (channel + 3) * 731 + channel * 1987) % 60013 - 30006);
}

static int64_t pts(const Case *c, int seq, int at)
{
    if (c->clock == MISSING || (c->clock == MIXED && (seq == 0 || seq == 3)))
        return AV_NOPTS_VALUE;
    return (c->clock == NEGATIVE ? -90001 : 3127) + av_rescale(at,90000,c->in_rate);
}

static AVFrame *make_input(Graph *g, const Case *c, int seq, int at, int count)
{
    AVFrame *f = av_frame_alloc();
    char id[16]; snprintf(id,sizeof(id),"%d",seq);
    if (!f) return NULL;
    f->format = AV_SAMPLE_FMT_S16P; f->sample_rate = c->in_rate; f->nb_samples = count;
    f->pts = pts(c,seq,at); f->pkt_dts = 37+seq; f->time_base = (AVRational){1,90000};
    if (av_channel_layout_copy(&f->ch_layout,&g->in) < 0 || av_frame_get_buffer(f,0) < 0 ||
        av_dict_set(&f->metadata,"packet",id,0) < 0) goto fail;
    for (int ch=0; ch<g->in.nb_channels; ch++)
        for (int i=0; i<count; i++)
            ((int16_t *)f->extended_data[ch])[i] = sample(at+i,ch);
    AVFrameSideData *matrix = av_frame_new_side_data(f,AV_FRAME_DATA_MATRIXENCODING,sizeof(enum AVMatrixEncoding));
    AVDownmixInfo *down = av_downmix_info_update_side_data(f);
    AVFrameSideData *cc = av_frame_new_side_data(f,AV_FRAME_DATA_A53_CC,3);
    if (!matrix || !down || !cc) goto fail;
    enum AVMatrixEncoding val = AV_MATRIX_ENCODING_DPLII;
    memcpy(matrix->data,&val,sizeof(val));
    down->preferred_downmix_type = AV_DOWNMIX_TYPE_LORO;
    down->lfe_mix_level = .0625;
    cc->data[0]=0x58; cc->data[1]=seq; cc->data[2]=0x71;
    return f;
fail:
    av_frame_free(&f);
    return NULL;
}

static int observe(Graph *g, const Case *c, AVFrame *f, FILE *pcm)
{
    const AVDictionaryEntry *tag = av_dict_get(f->metadata,"packet",NULL,0);
    AVFrameSideData *matrix = av_frame_get_side_data(f,AV_FRAME_DATA_MATRIXENCODING);
    AVFrameSideData *down = av_frame_get_side_data(f,AV_FRAME_DATA_DOWNMIX_INFO);
    AVFrameSideData *cc = av_frame_get_side_data(f,AV_FRAME_DATA_A53_CC);
    const int same = !av_channel_layout_compare(&g->in,&g->out);
    if (f->nb_samples <= 0 || f->format != c->format || f->sample_rate != c->out_rate ||
        av_channel_layout_compare(&f->ch_layout,&g->out)) return -1;
    if (tag) {
        g->tagged++;
        if (!cc || cc->size != 3 || cc->data[0]!=0x58 || cc->data[1] != atoi(tag->value) ||
            cc->data[2]!=0x71 || !!matrix != same || !!down != same) return -1;
        if (same && (matrix->size != sizeof(enum AVMatrixEncoding) || down->size != sizeof(AVDownmixInfo) ||
                     *(enum AVMatrixEncoding *)matrix->data != AV_MATRIX_ENCODING_DPLII ||
                     ((AVDownmixInfo *)down->data)->lfe_mix_level != .0625)) return -1;
    } else if (matrix || down || cc) {
        return -1;
    }
    const int planar=av_sample_fmt_is_planar(f->format);
    const int planes=planar ? f->ch_layout.nb_channels : 1;
    const size_t size=(size_t)f->nb_samples * av_get_bytes_per_sample(f->format) *
                      (planar ? 1 : f->ch_layout.nb_channels);
    for(int ch=0; ch<planes; ch++){
        if(fwrite(f->extended_data[ch],1,size,pcm)!=size) return -1;
        if(c->in_rate==c->out_rate && same && c->format==AV_SAMPLE_FMT_S16P)
            for(int i=0;i<f->nb_samples;i++)
                if(((int16_t *)f->extended_data[ch])[i]!=sample(g->samples+i,ch)) return -1;
    }
    if (!g->held_output) {
        g->held_output=av_frame_clone(f); g->saved_plane=av_buffer_alloc(size);
        if (!g->held_output || !g->saved_plane) return -1;
        memcpy(g->saved_plane->data,f->extended_data[0],size);
    }
    printf("%s frame=%d n=%d pts=%"PRId64" dts=%"PRId64" duration=%"PRId64" packet=%s matrix=%d downmix=%d cc=%d\n",
           c->name,g->frames++,f->nb_samples,f->pts,f->pkt_dts,f->duration,tag ? tag->value : "-",!!matrix,!!down,!!cc);
    g->samples+=f->nb_samples;
    return 0;
}

static int drain(Graph *g, const Case *c, FILE *pcm)
{
    AVFrame *f=av_frame_alloc();
    if (!f) return AVERROR(ENOMEM);
    int rc;
    while ((rc=av_buffersink_get_frame(g->sink,f))>=0) {
        if (observe(g,c,f,pcm)<0) {rc=AVERROR_BUG;break;}
        av_frame_unref(f);
    }
    av_frame_free(&f);
    return rc;
}

static void release(Graph *g)
{
    av_frame_free(&g->held_input);
    av_frame_free(&g->held_output);
    av_buffer_unref(&g->saved_plane);
    avfilter_graph_free(&g->graph);
    av_channel_layout_uninit(&g->in);
    av_channel_layout_uninit(&g->out);
}

static int stream(const Case *c, FILE *pcm)
{
    static const int sizes[]={3,11,79,521,7,193,2,615};
    Graph g={0}; int at=0, rc=-1;
    if (open_graph(&g,c)<0 || inspect(&g,c)<0) goto done;
    for(int seq=0;seq<(int)(sizeof(sizes)/sizeof(sizes[0]));seq++){
        AVFrame *in=make_input(&g,c,seq,at,sizes[seq]);
        if(!in)goto done;
        if (seq==0) g.held_input=av_frame_clone(in);
        int sent=av_buffersrc_write_frame(g.src,in);
        av_frame_free(&in);
        if(sent<0 || !g.held_input || drain(&g,c,pcm)!=AVERROR(EAGAIN)) goto done;
        at+=sizes[seq];
    }
    int64_t end=pts(c,8,at);
    if (av_buffersrc_close(g.src,end,0)<0 || drain(&g,c,pcm)!=AVERROR_EOF || drain(&g,c,pcm)!=AVERROR_EOF ||
        !g.tagged || !g.held_output) goto done;
    avfilter_graph_free(&g.graph);
    if(!av_frame_get_plane_buffer(g.held_input,0) || !av_frame_get_plane_buffer(g.held_output,0) ||
        memcmp(g.held_output->data[0],g.saved_plane->data,g.saved_plane->size) ||
        !av_frame_get_side_data(g.held_input,AV_FRAME_DATA_MATRIXENCODING) ||
        g.held_input->pts!=pts(c,0,0))goto done;
    for(int ch=0;ch<g.in.nb_channels;ch++)
        for(int i=0;i<g.held_input->nb_samples;i++)
            if(((int16_t *)g.held_input->extended_data[ch])[i]!=sample(i,ch))goto done;
    printf("%s EOF close=%"PRId64" in=%d out=%d frames=%d retained=yes\n",c->name,end,at,g.samples,g.frames);
    rc=0;
done:
    release(&g);
    return rc;
}

static int failed_buffer(void)
{
    Graph g={0};const Case *c=&cases[0];int result=-1;
    AVFrame *input=NULL,*out=av_frame_alloc();
    if(!out || open_graph(&g,c)<0 || !(input=make_input(&g,c,0,0,8192)) ||
       av_buffersrc_write_frame(g.src,input)<0)goto done;
    av_max_alloc(4096);
    int rc=av_buffersink_get_frame(g.sink,out);
    av_max_alloc(INT_MAX);
    if(rc==AVERROR(ENOMEM) && !out->buf[0] && av_frame_is_writable(input) &&
       ((int16_t *)input->data[0])[8191]==sample(8191,0)){
        printf("allocation output=%d retained=yes\n",rc);result=0;
    }
done:
    av_frame_free(&input);av_frame_free(&out);release(&g);return result;
}

int main(int argc,char **argv)
{
    if(argc!=2)return 2;
    FILE *pcm=fopen(argv[1],"wb");
    if(!pcm)return 2;
    for(unsigned i=0;i<sizeof(cases)/sizeof(cases[0]);i++)
        if(stream(&cases[i],pcm)<0){fprintf(stderr,"aresample: %s failed\n",cases[i].name);return 1;}
    if(failed_buffer()<0){fprintf(stderr,"aresample allocation failure path\n");return 1;}
    return fclose(pcm)!=0;
}
