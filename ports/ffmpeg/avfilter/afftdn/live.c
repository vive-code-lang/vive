/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/channel_layout.h"
#include "libavutil/error.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

static void log_profile(void *ctx, int level, const char *format, va_list args)
{
    if (!strcmp(format, "bn=") || !strcmp(format, "%f ") ||
        !strcmp(format, "\n") || !strcmp(format, "Custom band noise must be float.\n"))
        vfprintf(stderr, format, args);
}

static int command(AVFilterGraph *graph, const char *name, const char *value)
{
    int status = avfilter_graph_send_command(graph, "dn", name, value, NULL, 0, 0);
    fprintf(stderr, "command %s %s %d\n", name, value, status);
    return status;
}

/* Two channels with different noise floors and a sparse transient. All source
 * samples are exact binary fractions in either negotiated sample format. */
static double signal_at(unsigned n, unsigned ch)
{
    uint32_t x = n + (ch + 1) * UINT32_C(0x9e3779b9);
    x = (x ^ (x >> 16)) * UINT32_C(0x7feb352d);
    x = (x ^ (x >> 15)) * UINT32_C(0x846ca68b);
    x ^= x >> 16;
    return ((int)(x & 65535) - 32768) * (ch ? 0x1p-18 : 0x1p-23) +
           (n % 167 == 0 ? 0.25 : 0);
}

static AVFrame *input_frame(enum AVSampleFormat fmt, int rate, int pos, int count, int serial)
{
    AVFrame *f = av_frame_alloc();
    char tag[32];
    if (!f)
        return NULL;
    f->format = fmt;
    f->sample_rate = rate;
    f->nb_samples = count;
    f->pts = 123 + pos;
    f->duration = count;
    f->time_base = (AVRational){ 1, rate };
    av_channel_layout_default(&f->ch_layout, 2);
    snprintf(tag, sizeof(tag), "input-%d", serial);
    if (av_frame_get_buffer(f, 0) < 0 || av_dict_set(&f->metadata, "afftdn-test", tag, 0) < 0) {
        av_frame_free(&f);
        return NULL;
    }
    for (int ch = 0; ch < 2; ch++) {
        for (int i = 0; i < count; i++) {
            if (fmt == AV_SAMPLE_FMT_FLTP)
                ((float *)f->extended_data[ch])[i] = signal_at(pos + i, ch);
            else
                ((double *)f->extended_data[ch])[i] = signal_at(pos + i, ch);
        }
    }
    return f;
}

static int held_unchanged(const AVFrame *f, int pos)
{
    for (int ch = 0; ch < 2; ch++) {
        for (int i = 0; i < f->nb_samples; i++) {
            double got = f->format == AV_SAMPLE_FMT_FLTP ?
                ((float *)f->extended_data[ch])[i] : ((double *)f->extended_data[ch])[i];
            if (got != signal_at(pos + i, ch))
                return 0;
        }
    }
    return 1;
}

typedef struct Observation {
    int frames, samples;
} Observation;

static int drain(AVFilterContext *sink, AVFrame *out, Observation *obs, uintptr_t direct, int expect_alias)
{
    int ret;
    while ((ret = av_buffersink_get_frame(sink, out)) >= 0) {
        const AVDictionaryEntry *tag = av_dict_get(out->metadata, "afftdn-test", NULL, 0);
        int width = av_get_bytes_per_sample(out->format);
        int alias = direct ? direct == (uintptr_t)out->extended_data[0] : -1;
        if (!tag || out->pts != 123 + obs->samples || (expect_alias >= 0 && alias != expect_alias))
            return AVERROR_INVALIDDATA;
        fprintf(stderr, "frame %d %"PRId64" %"PRId64" %d %d %d %s %d\n",
                obs->frames, out->pts, out->duration, out->nb_samples,
                out->sample_rate, out->format, tag->value, alias);
        for (int ch = 0; ch < out->ch_layout.nb_channels; ch++) {
            if (fwrite(out->extended_data[ch], width, out->nb_samples, stdout) != out->nb_samples)
                return AVERROR(EIO);
        }
        obs->samples += out->nb_samples;
        obs->frames++;
        av_frame_unref(out);
    }
    fprintf(stderr, "sink %d\n", ret);
    return ret;
}

static int run(enum AVSampleFormat fmt, int rounding, size_t allocation_limit)
{
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    const int rate = 16000, hop = rate / 80;
    const int chunks[] = { hop, hop, hop, hop, hop, hop, hop, hop, hop - 1, 1, 7 };
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *src, *dn, *sink;
    AVFrame *in = NULL, *held = NULL, *out = av_frame_alloc();
    Observation obs = { 0 };
    char args[128];
    int pos = 0, ret = AVERROR_INVALIDDATA;
    if (!graph || !out || fesetround(modes[rounding]))
        goto done;

    /* Run on the calling thread so the graph inherits each requested mode. */
    graph->nb_threads = 1;
    snprintf(args, sizeof(args), "sample_fmt=%s:channel_layout=stereo:sample_rate=%d:time_base=1/%d",
             av_get_sample_fmt_name(fmt), rate, rate);
    if (avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), "src", args, NULL, graph) < 0 ||
        avfilter_graph_create_filter(&dn, avfilter_get_by_name("afftdn"), "dn",
                                     "nt=c:bn=-41|3|9|bad|12:tn=1:tr=1:gs=3:enable=not(between(n,4,5))",
                                     NULL, graph) < 0 ||
        avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "sink", NULL, NULL, graph) < 0 ||
        avfilter_link(src, 0, dn, 0) < 0 || avfilter_link(dn, 0, sink, 0) < 0)
        goto done;
    if (allocation_limit) {
        av_max_alloc(allocation_limit);
        int config = avfilter_graph_config(graph, NULL);
        av_max_alloc(INT_MAX);
        fprintf(stderr, "allocation %zu %d\n", allocation_limit, config);
        ret = config == AVERROR(ENOMEM) ? 0 : AVERROR_INVALIDDATA;
        goto done;
    }
    if (avfilter_graph_config(graph, NULL) < 0)
        goto done;
    if (drain(sink, out, &obs, 0, -1) != AVERROR(EAGAIN))
        goto done;
    for (int i = 0; i < (int)(sizeof(chunks) / sizeof(chunks[0])); i++) {
        int keep = i & 1;
        /* Start, end, ignore a second end, then recapture after reconfiguration. */
        if ((i == 0 && command(graph, "sn", "start") < 0) ||
            (i == 2 && command(graph, "sample_noise", "stop") < 0) ||
            (i == 3 && command(graph, "sn", "end") < 0) ||
            (i == 4 && command(graph, "nl", "max") < 0) ||
            (i == 5 && (command(graph, "nl", "average") < 0 || command(graph, "tr", "0") < 0)) ||
            (i == 6 && (command(graph, "sn", "begin") < 0 || command(graph, "nl", "none") < 0)) ||
            (i == 7 && (command(graph, "sn", "end") < 0 || command(graph, "nr", "19.5") < 0)) ||
            (i == 8 && command(graph, "om", "noise") < 0) ||
            (i == 9 && command(graph, "nf", "-63") < 0))
            goto done;
        in = input_frame(fmt, rate, pos, chunks[i], i);
        if (!in)
            goto done;
        uintptr_t plane = (uintptr_t)in->extended_data[0];
        if (keep && !(held = av_frame_clone(in)))
            goto done;
        if (av_buffersrc_add_frame(src, in) < 0)
            goto done;
        av_frame_free(&in);
        int direct = chunks[i] == hop;
        if (drain(sink, out, &obs, direct ? plane : 0, direct ? !keep : -1) != AVERROR(EAGAIN) ||
            (held && !held_unchanged(held, pos)))
            goto done;
        av_frame_free(&held);
        pos += chunks[i];
    }
    if (command(graph, "nr", "1000") >= 0 || command(graph, "no_such_option", "1") >= 0 ||
        av_buffersrc_close(src, 123 + pos, 0) < 0 ||
        drain(sink, out, &obs, 0, -1) != AVERROR_EOF ||
        drain(sink, out, &obs, 0, -1) != AVERROR_EOF ||
        obs.samples != pos || obs.frames != 10)
        goto done;
    ret = 0;
done:
    if (ret < 0)
        fprintf(stderr, "failure after %d frames, %d samples, input %d\n", obs.frames, obs.samples, pos);
    av_frame_free(&held);
    av_frame_free(&in);
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    return ret;
}

int main(int argc, char **argv)
{
    int status, previous = fegetround();
    if (argc != 3 && argc != 4)
        return 2;
    int mode = atoi(argv[2]);
    if (mode < 0 || mode > 3)
        return 2;
    av_log_set_callback(log_profile);
    status = run(atoi(argv[1]) == 4 ? AV_SAMPLE_FMT_FLTP : AV_SAMPLE_FMT_DBLP, mode,
                 argc == 4 ? strtoul(argv[3], NULL, 10) : 0);
    fesetround(previous);
    return status < 0;
}
