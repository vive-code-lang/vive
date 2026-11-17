/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/adler32.h"

static const int sizes[] = { 7, 101, 29, 333, 113, 1, 237, 51, 113, 191, 11, 73 };
enum { FRAMES = sizeof(sizes) / sizeof(*sizes) };

typedef struct Evidence {
    int fmt, width, held, seen;
    AVBufferRef *reference[FRAMES];
    uint8_t *plane[FRAMES];
    uint32_t original[FRAMES];
} Evidence;

static void fill(AVFrame *in, int start, int size, int fmt)
{
    for (int ch = 0; ch < 2; ch++) {
        for (int i = 0; i < size; i++) {
            int n = start + i;
            double v = n < 280 ? (ch ? .25 : .05) : (double)((n * (ch + 7) % 127) - 63) / 128.;
            if (n >= 411 && n < 478)
                v *= 0.00001;
            if (fmt == AV_SAMPLE_FMT_FLTP)
                ((float *)in->extended_data[ch])[i] = v;
            else
                ((double *)in->extended_data[ch])[i] = v;
        }
    }
}

static int collect(AVFilterContext *sink, AVFrame *out, Evidence *e, int done)
{
    int status;
    while ((status = av_buffersink_get_frame(sink, out)) >= 0) {
        const AVDictionaryEntry *tag = av_dict_get(out->metadata, "speech", NULL, 0);
        int i = e->seen++, alias;
        if (i >= FRAMES || !tag || atoi(tag->value) != i || out->pts != 76 + 809 * i ||
            out->nb_samples != sizes[i] || out->format != e->fmt)
            return 1;
        size_t bytes = (size_t)out->nb_samples * e->width;
        alias = out->extended_data[0] == e->plane[i];
        if (alias == e->held)
            return 1;
        if (e->held && (av_buffer_get_ref_count(e->reference[i]) != 1 ||
                       av_adler32_update(1, e->reference[i]->data, bytes) != e->original[i]))
            return 1;
        printf("audio %d %d %d %"PRId64" %d %08"PRIx32" %08"PRIx32"\n", e->fmt, alias, i,
               out->pts, out->nb_samples,
               (uint32_t)av_adler32_update(1, out->extended_data[0], bytes),
               (uint32_t)av_adler32_update(1, out->extended_data[1], bytes));
        av_buffer_unref(&e->reference[i]);
        av_frame_unref(out);
    }
    if (status != (done ? AVERROR_EOF : AVERROR(EAGAIN))) {
        fprintf(stderr, "speech sink returned %d after %d frames, held %d, format %d\n",
                status, e->seen, e->held, e->fmt);
        return 1;
    }
    return 0;
}

static int cases(int fmt, int held, int link, int mode, int limited)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *src = NULL, *norm = NULL, *sink = NULL;
    AVFrame *in = NULL, *out = av_frame_alloc();
    Evidence e = { .fmt = fmt, .width = av_get_bytes_per_sample(fmt), .held = held };
    int result = 1, samples = 0, status;
    char input[126], opts[96];
    if (!graph || !out || fesetround(mode))
        goto end;
    graph->nb_threads = 1;
    snprintf(input,sizeof(input),"sample_fmt=%s:sample_rate=8000:channel_layout=stereo:time_base=1/8000",
             av_get_sample_fmt_name(fmt));
    snprintf(opts,sizeof(opts),"link=%d:channels=FL:threshold=.017:rms=.28:raise=.031:fall=.021",link);
    if (avfilter_graph_create_filter(&src,avfilter_get_by_name("abuffer"),"src",input,NULL,graph) < 0 ||
        avfilter_graph_create_filter(&norm,avfilter_get_by_name("speechnorm"),"speech",opts,NULL,graph) < 0 ||
        avfilter_graph_create_filter(&sink,avfilter_get_by_name("abuffersink"),"sink",NULL,NULL,graph) < 0 ||
        avfilter_link(src,0,norm,0) < 0 || avfilter_link(norm,0,sink,0) < 0)
        goto end;
    if (limited) av_max_alloc(1024 * 1024);
    status = avfilter_graph_config(graph,NULL);
    av_max_alloc(SIZE_MAX);
    if (limited) {
        printf("sizing %d\n",status);
        result = status != AVERROR(ENOMEM);
        goto end;
    }
    if (status < 0) goto end;
    for (int i = 0; i < FRAMES; i++) {
        int size = sizes[i];
        char tag[12];
        in = av_frame_alloc();
        if (!in) goto end;
        in->format = fmt;
        in->sample_rate = 8000;
        in->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_STEREO;
        in->nb_samples = size;
        in->pts = 76 + 809 * i;
        snprintf(tag,sizeof(tag),"%d",i);
        if (av_frame_get_buffer(in,0) < 0 || av_dict_set(&in->metadata,"speech",tag,0) < 0)
            goto end;
        fill(in,samples,size,fmt);
        e.plane[i] = in->extended_data[0];
        if (held) {
            e.reference[i] = av_buffer_ref(in->buf[0]);
            if (!e.reference[i]) goto end;
            e.original[i] = av_adler32_update(1,e.plane[i],(size_t)size*e.width);
        }
        status = av_buffersrc_add_frame(src, in);
        if (status < 0 || collect(sink, out, &e, 0)) {
            fprintf(stderr, "speech input %d, source %d, link %d, rounding %d\n", i, status, link, mode);
            goto end;
        }
        av_frame_free(&in);
        samples += size;
        if (i == 2 || i == 5 || i == 7 || i == 8) {
            const char *cmd = i == 2 ? "link" : i == 5 ? "threshold" : "enable";
            const char *arg = i == 2 ? (link ? "0" : "1") : i == 5 ? ".291" : i == 7 ? "0" : "1";
            status = avfilter_process_command(norm,cmd,arg,NULL,0,0);
            if (status < 0) goto end;
            printf("command %s %s %d\n",cmd,arg,status);
        }
    }
    if (av_buffersrc_add_frame(src,NULL) < 0 || collect(sink,out,&e,1) || collect(sink,out,&e,1) || e.seen != FRAMES)
        goto end;
    result = 0;
end:
    for (int i = 0; i < FRAMES; i++) av_buffer_unref(&e.reference[i]);
    av_frame_free(&in);
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    return result;
}

int main(void)
{
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    for (unsigned n = 0; n < sizeof(modes)/sizeof(*modes); n++)
        for (int held = 0; held < 2; held++)
            for (int link = 0; link < 2; link++)
                if (cases(AV_SAMPLE_FMT_FLTP,held,link,modes[n],0) ||
                    cases(AV_SAMPLE_FMT_DBLP,held,link,modes[n],0))
                    return 1;
    return cases(AV_SAMPLE_FMT_DBLP,0,0,FE_TONEAREST,1);
}
