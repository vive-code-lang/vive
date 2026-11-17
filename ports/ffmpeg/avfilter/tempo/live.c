/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/adler32.h"

static void fill(AVFrame *frame, int start)
{
    int channels = frame->ch_layout.nb_channels;
    for (int i = 0; i < frame->nb_samples; i++) {
        for (int ch = 0; ch < channels; ch++) {
            int k = i * channels + ch;
            int16_t value = ((start + i) * 1181 + (i % 337) * 151 + ch * 93) % 65535 - 32767;
            switch (frame->format) {
            case AV_SAMPLE_FMT_U8:  frame->data[0][k] = (value + 32768) >> 8; break;
            case AV_SAMPLE_FMT_S16: ((int16_t *)frame->data[0])[k] = value; break;
            case AV_SAMPLE_FMT_S32: ((int32_t *)frame->data[0])[k] = value * 65536; break;
            case AV_SAMPLE_FMT_FLT: ((float *)frame->data[0])[k] = value / 32768.f; break;
            case AV_SAMPLE_FMT_DBL: ((double *)frame->data[0])[k] = value / 32768.; break;
            }
        }
    }
}

static int collect(AVFilterContext *sink, AVFrame *frame, int mode, int fmt, int rate, int end, int *samples)
{
    int status;
    while ((status = av_buffersink_get_frame(sink, frame)) >= 0) {
        const AVDictionaryEntry *tag = av_dict_get(frame->metadata, "frame", NULL, 0);
        size_t n = (size_t)frame->nb_samples * frame->ch_layout.nb_channels * av_get_bytes_per_sample(fmt);
        AVRational tb = av_buffersink_get_time_base(sink);
        int64_t pts = av_rescale_q(*samples, (AVRational){1,rate}, tb) + av_rescale_q(-61, (AVRational){1,2 * rate}, tb);
        if (frame->format != fmt || frame->pts != pts || frame->nb_samples <= 0 || frame->sample_rate != rate)
            return 1;
        printf("frame %d %d %d %"PRId64" %d %s %08"PRIx32"\n", mode, fmt, rate, frame->pts, frame->nb_samples,
               tag ? tag->value : "-", (uint32_t)av_adler32_update(1, frame->data[0], n));
        *samples += frame->nb_samples;
        av_frame_unref(frame);
    }
    return status != (end ? AVERROR_EOF : AVERROR(EAGAIN));
}

static int observe(enum AVSampleFormat fmt, int mode, int rate)
{
    const int sizes[] = { 41,397,73,817,229,3,675,139,37,1033,829,201 };
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *src = NULL, *dsp = NULL, *sink = NULL;
    AVFrame *out = av_frame_alloc(), *in = NULL;
    AVBufferRef *witness = NULL;
    char options[140];
    int read = 0, written = 0, status = 1;
    if (!graph || !out || fesetround(mode))
        goto done;
    graph->nb_threads = 1;
    snprintf(options, sizeof(options), "sample_fmt=%s:sample_rate=%d:channel_layout=stereo:time_base=1/%d",
             av_get_sample_fmt_name(fmt), rate, 2 * rate);
    if (avfilter_graph_create_filter(&src,avfilter_get_by_name("abuffer"),"source",options,NULL,graph) < 0 ||
        avfilter_graph_create_filter(&dsp,avfilter_get_by_name("atempo"),"tempo","1.37",NULL,graph) < 0 ||
        avfilter_graph_create_filter(&sink,avfilter_get_by_name("abuffersink"),"output",NULL,NULL,graph) < 0 ||
        avfilter_link(src,0,dsp,0) < 0 || avfilter_link(dsp,0,sink,0) < 0 || avfilter_graph_config(graph,NULL) < 0)
        goto done;
    for (unsigned i = 0; i < sizeof(sizes) / sizeof(*sizes); i++) {
        char index[20];
        in = av_frame_alloc();
        if (!in)
            goto done;
        in->format = fmt;
        in->sample_rate = rate;
        in->nb_samples = sizes[i];
        in->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_STEREO;
        in->pts = -61 + read * 2 + (i > 4 ? 12345 : 0);
        snprintf(index,sizeof(index),"%u",i);
        if (av_dict_set(&in->metadata,"frame",index,0) < 0 || av_frame_get_buffer(in,0) < 0)
            goto done;
        fill(in,read);
        witness = av_buffer_ref(in->buf[0]);
        if (!witness || av_buffersrc_add_frame(src,in) < 0 || collect(sink,out,mode,fmt,rate,0,&written) ||
            av_buffer_get_ref_count(witness) != 1)
            goto done;
        av_buffer_unref(&witness);
        av_frame_free(&in);
        read += sizes[i];
        if (i == 3 || i == 7) {
            const char *rate = i == 3 ? ".74" : "2.11";
            int accepted = avfilter_process_command(dsp,"tempo",rate,NULL,0,0);
            if (accepted < 0)
                goto done;
            printf("command %s %d\n",rate,accepted);
        }
        if (i == 5) {
            int refused = avfilter_process_command(dsp,"invalid","1",NULL,0,0);
            if (refused >= 0)
                goto done;
            printf("unknown %d\n",refused);
        }
    }
    if (av_buffersrc_add_frame(src,NULL) < 0 || collect(sink,out,mode,fmt,rate,1,&written) ||
        collect(sink,out,mode,fmt,rate,1,&written) || !written)
        goto done;
    printf("eof %d %d\n",read,written);
    status = 0;
done:
    av_buffer_unref(&witness);
    av_frame_free(&in);
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    return status;
}

static int refused(int limited)
{
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *in, *tempo, *out;
    const char *options = limited ? "sample_fmt=dbl:sample_rate=48000:channel_layout=stereo:time_base=1/48000"
                                  : "sample_fmt=fltp:sample_rate=8000:channel_layout=stereo:time_base=1/8000";
    int failed = 1;
    if (!graph)
        return 1;
    graph->nb_threads = 1;
    avfilter_graph_set_auto_convert(graph, AVFILTER_AUTO_CONVERT_NONE);
    if (avfilter_graph_create_filter(&in, avfilter_get_by_name("abuffer"), "source", options, NULL, graph) >= 0 &&
        avfilter_graph_create_filter(&tempo, avfilter_get_by_name("atempo"), "tempo", NULL, NULL, graph) >= 0 &&
        avfilter_graph_create_filter(&out, avfilter_get_by_name("abuffersink"), "output", NULL, NULL, graph) >= 0 &&
        avfilter_link(in, 0, tempo, 0) >= 0 && avfilter_link(tempo, 0, out, 0) >= 0) {
        int status;
        if (limited)
            av_max_alloc(56 * 1024);
        status = avfilter_graph_config(graph, NULL);
        av_max_alloc(SIZE_MAX);
        printf("refused %d %d\n", limited, status);
        failed = status != (limited ? AVERROR(ENOMEM) : AVERROR(EINVAL));
    }
    avfilter_graph_free(&graph);
    return failed;
}

int main(void)
{
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    const enum AVSampleFormat formats[] = { AV_SAMPLE_FMT_U8, AV_SAMPLE_FMT_S16, AV_SAMPLE_FMT_S32,
                                            AV_SAMPLE_FMT_FLT, AV_SAMPLE_FMT_DBL };
    for (unsigned m = 0; m < sizeof(modes) / sizeof(*modes); m++)
        for (unsigned f = 0; f < sizeof(formats) / sizeof(*formats); f++)
            if (observe(formats[f],modes[m],8000))
                return 1;
    for (unsigned m = 0; m < sizeof(modes) / sizeof(*modes); m++)
        if (observe(AV_SAMPLE_FMT_FLT, modes[m], 48) || observe(AV_SAMPLE_FMT_DBL, modes[m], 96))
            return 1;
    return refused(0) || refused(1);
}
