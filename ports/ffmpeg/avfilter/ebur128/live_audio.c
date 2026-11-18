/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/intfloat.h"
#include "libavutil/mathematics.h"
#include "libavutil/opt.h"

typedef struct Case {
    const char *name, *layout, *options;
    int rate, channels, seconds, exact_hops, nonfinite;
} Case;

static const Case cases[] = {
    {"mono", "mono", "metadata=1:peak=sample+true:dualmono=1:panlaw=-4.2", 8000,1,7,1,0},
    {"stereo", "stereo", "metadata=1:peak=sample+true", 11025,2,7,0,0},
    {"weighted", "5.1", "metadata=1:peak=sample", 16000,6,7,0,0},
    {"variable", "stereo", "metadata=0:peak=sample", 44100,2,1,0,0},
    {"ieee", "stereo", "metadata=1:peak=sample", 8000,2,1,1,1},
};

typedef struct Track {
    const Case *test;
    int mode, frames, samples;
    double *expected;
    AVFrame *retained;
    int held_start;
} Track;

static void input(double *out, const Case *c, int samples)
{
    static const double envelope[] = {0, 0x1p-22, .75, .3125, .015625, .875, .046875, .25};
    for (int n = 0; n < samples; n++) {
        int epoch = 8LL * n / (c->seconds * c->rate + 31);
        for (int ch = 0; ch < c->channels; ch++) {
            double magnitude = envelope[(epoch + (ch == 3 ? 3 : 0)) % 8];
            int phase = (n * (7 + 3*ch) + ch * 43) % (139 - ch) - 66;
            out[n * c->channels + ch] = phase * 0x1p-7 * magnitude;
        }
    }
    if (c->nonfinite) {
        static const uint64_t values[] = { 0x8000000000000000ULL, 0x7ff8000000000519ULL,
                                           0xfff8000000000035ULL, 0x7ff0000000000000ULL, 1ULL,
                                           0xfff0000000000000ULL };
        for (size_t j = 0; j < sizeof(values)/sizeof(*values); j++)
            out[305 + 317 * j] = av_int2double(values[j]);
    }
}

static int options(const AVFilterContext *meter)
{
    const char *names[] = {"integrated","range","lra_low","lra_high","sample_peak","true_peak"};
    for (size_t j = 0; j < sizeof(names)/sizeof(*names); j++) {
        double v;
        if (av_opt_get_double(meter->priv,names[j],0,&v) < 0) return 1;
        printf(" %s=%016"PRIx64, names[j],av_double2int(v));
    }
    return 0;
}

static void tag(const AVFrame *out, const char *key)
{
    const AVDictionaryEntry *entry = av_dict_get(out->metadata,key,NULL,0);
    printf(" %s=%s",key,entry ? entry->value : "-");
}

static int drain(AVFilterContext *sink, AVFilterContext *meter, AVFrame *out, Track *t, int closed)
{
    const char *fields[] = {"M","S","I","LRA","LRA.low","LRA.high","sample_peak","true_peak"};
    const Case *c = t->test;
    int ret;
    while ((ret = av_buffersink_get_frame(sink,out)) >= 0) {
        size_t first = (size_t)t->samples * c->channels;
        size_t bytes = (size_t)out->nb_samples * c->channels * sizeof(double);
        char key[64];
        if (out->format != AV_SAMPLE_FMT_DBL || out->ch_layout.nb_channels != c->channels ||
            memcmp(out->data[0], t->expected + first, bytes))
            return 1;
        printf("%s %d %d pts=%"PRId64" duration=%"PRId64" n=%d tags=%d",c->name,t->mode,t->frames,
               out->pts,out->duration,out->nb_samples,av_dict_count(out->metadata));
        if (options(meter)) return 1;
        tag(out,"source");
        for (size_t j = 0; j < sizeof(fields)/sizeof(*fields); j++) {
            snprintf(key,sizeof(key),"lavfi.r128.%s",fields[j]);
            tag(out,key);
        }
        for (int ch = 0; ch < c->channels; ch++) {
            snprintf(key,sizeof(key),"lavfi.r128.sample_peaks_ch%d",ch);
            tag(out,key);
            snprintf(key,sizeof(key),"lavfi.r128.true_peaks_ch%d",ch);
            tag(out,key);
        }
        if (t->retained && t->held_start == t->samples)
            printf(" aliases=%d",t->retained->data[0] == out->data[0]);
        putchar('\n');
        t->frames++;
        t->samples += out->nb_samples;
        av_frame_unref(out);
    }
    return ret != (closed ? AVERROR_EOF : AVERROR(EAGAIN));
}

static int run(const Case *c, int mode)
{
    int hop = c->rate/10, total = c->seconds * c->rate + 31;
    int sizes[] = {hop/3, 2*hop+7, hop/2+1, 3*hop-23, hop/4, hop+41};
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *src, *meter, *sink;
    AVFrame *in = NULL, *out = av_frame_alloc();
    const AVRational sample_clock = {1,c->rate}, input_clock = {1,90000};
    Track t = {.test=c,.mode=mode};
    int n = 0, sequence = 0, rc = 1;
    char args[192], opt[160];
    if (!graph || !out || fesetround(mode)) goto done;
    graph->nb_threads = 1;
    t.expected = av_malloc_array(total,(size_t)c->channels * sizeof(double));
    if (!t.expected) goto done;
    input(t.expected,c,total);
    snprintf(args,sizeof(args),"sample_fmt=dbl:sample_rate=%d:channel_layout=%s:time_base=1/90000",c->rate,c->layout);
    snprintf(opt,sizeof(opt),"%s:framelog=quiet",c->options);
    if (avfilter_graph_create_filter(&src,avfilter_get_by_name("abuffer"),NULL,args,NULL,graph) < 0 ||
        avfilter_graph_create_filter(&meter,avfilter_get_by_name("ebur128"),NULL,opt,NULL,graph) < 0 ||
        avfilter_graph_create_filter(&sink,avfilter_get_by_name("abuffersink"),NULL,NULL,NULL,graph) < 0 ||
        avfilter_link(src,0,meter,0) < 0 || avfilter_link(meter,0,sink,0) < 0 || avfilter_graph_config(graph,NULL) < 0)
        goto done;
    printf("%s %d initial",c->name,mode);
    if (options(meter)) goto done;
    putchar('\n');
    while (n < total) {
        int count = c->exact_hops ? hop : sizes[sequence % (sizeof(sizes)/sizeof(*sizes))];
        char seq[24];
        if (count > total - n) count = total - n;
        if (!(in = av_frame_alloc())) goto done;
        in->format = AV_SAMPLE_FMT_DBL;
        in->sample_rate = c->rate;
        in->nb_samples = count;
        in->pts = 317 + av_rescale_q(n,sample_clock,input_clock) + (n > total/3 ? 5777 : 0);
        in->duration = av_rescale_q(count,sample_clock,input_clock);
        if (av_channel_layout_from_string(&in->ch_layout,c->layout) < 0 || av_frame_get_buffer(in,0) < 0)
            goto done;
        memcpy(in->data[0], t.expected + (size_t)n*c->channels, (size_t)count*c->channels*sizeof(double));
        snprintf(seq,sizeof(seq),"%d",sequence++);
        if (av_dict_set(&in->metadata,"source",seq,0) < 0) goto done;
        if (sequence == 3) {
            if (!(t.retained = av_frame_clone(in))) goto done;
            t.held_start = n;
        }
        if (av_buffersrc_write_frame(src,in) < 0 || drain(sink,meter,out,&t,0)) goto done;
        av_frame_free(&in);
        n += count;
    }
    if (av_buffersrc_write_frame(src,NULL) < 0 || drain(sink,meter,out,&t,1) || t.samples != total || !t.retained)
        goto done;
    if (memcmp(t.retained->data[0],t.expected + (size_t)t.held_start*c->channels,
               (size_t)t.retained->nb_samples*c->channels*sizeof(double)) ||
        !av_dict_get(t.retained->metadata,"source",NULL,0) ||
        av_dict_get(t.retained->metadata,"lavfi.r128.M",NULL,0))
        goto done;
    printf("%s %d eof",c->name,mode);
    if (options(meter)) goto done;
    putchar('\n');
    rc = 0;
done:
    if (rc) fprintf(stderr,"ebur128 %s mode %d: %d/%d samples in %d outputs\n",c->name,mode,t.samples,n,t.frames);
    av_free(t.expected);
    av_frame_free(&t.retained);
    av_frame_free(&in);
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    return rc;
}

int main(void)
{
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    av_log_set_level(AV_LOG_ERROR);
    for (size_t m = 0; m < sizeof(modes)/sizeof(*modes); m++)
        for (size_t i = 0; i < sizeof(cases)/sizeof(*cases); i++)
            if (run(&cases[i],modes[m])) return 1;
    return 0;
}
