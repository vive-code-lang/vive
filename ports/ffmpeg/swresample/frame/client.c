/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/channel_layout.h"
#include "libavutil/frame.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include "libswresample/swresample.h"

static void require(int condition, const char *operation)
{
    if (!condition) {
        fprintf(stderr, "failed: %s\n", operation);
        exit(1);
    }
}

static AVFrame *audio(int format, int rate, int channels, int samples)
{
    AVFrame *f = av_frame_alloc();
    require(f != NULL, "allocate AVFrame");
    f->sample_rate = rate;
    f->format = format;
    av_channel_layout_default(&f->ch_layout, channels);
    f->nb_samples = samples;
    if (samples > 0)
        require(av_frame_get_buffer(f, 0) == 0, "allocate audio");
    return f;
}

static void input_pattern(AVFrame *f, unsigned seed)
{
    int planes = av_sample_fmt_is_planar(f->format) ? f->ch_layout.nb_channels : 1;
    int bytes = av_get_bytes_per_sample(f->format) * f->nb_samples * f->ch_layout.nb_channels / planes;
    for (int p = 0; p < planes; p++)
        for (int i = 0; i < bytes; i++)
            f->extended_data[p][i] = 13 * i + 31 * p + seed;
}

static int convert(const char *name, SwrContext *s, AVFrame *out, const AVFrame *in, FILE *pcm)
{
    int rc = swr_convert_frame(s, out, in);
    int initialized = swr_is_initialized(s);
    printf("%s %d %d %d %d %lld %ld\n", name, rc, initialized,
           out ? out->nb_samples : -1, out ? out->linesize[0] : -1,
           (long long)(initialized ? swr_get_delay(s, 48000) : 0), ftell(pcm));
    if (rc == 0 && out && out->nb_samples > 0) {
        int planes = av_sample_fmt_is_planar(out->format) ? out->ch_layout.nb_channels : 1;
        size_t bytes = (size_t)av_get_bytes_per_sample(out->format) * out->ch_layout.nb_channels *
                       out->nb_samples / planes;
        for (int p = 0; p < planes; p++)
            require(fwrite(out->extended_data[p], 1, bytes, pcm) == bytes, "write PCM");
    }
    return rc;
}

static void scenario(FILE *pcm, int format, int channels)
{
    SwrContext *s = swr_alloc();
    AVFrame *in = audio(format, 48000, channels, 193);
    AVFrame *same = audio(format, 48000, channels, 0);
    AVFrame *out = audio(format, 32000, channels, 0);
    AVFrame *small = audio(format, 32000, channels, 11);
    AVFrame *drain = audio(format, 32000, channels, 0);
    input_pattern(in, 1);
    require(s != NULL && swr_config_frame(s, NULL, NULL) == 0, "empty configuration");
    require(convert("setup", s, out, in, pcm) == 0 && out->nb_samples > 0, "rate conversion");
    require(convert("small", s, small, in, pcm) == 0 && small->nb_samples == 11, "limited capacity");
    small->nb_samples = 0;
    require(convert("available", s, small, NULL, pcm) == 0 && small->nb_samples > 11, "padded capacity");
    require(convert("buffer", s, NULL, in, pcm) == 0, "buffer input");
    require(convert("drain", s, drain, NULL, pcm) == 0 && drain->nb_samples > 0, "drain queue");
    require(convert("empty", s, drain, NULL, pcm) == 0 && drain->nb_samples == 0, "drain again");
    require(convert("null", s, NULL, NULL, pcm) == 0, "null output and input");

    in->sample_rate = 44100;
    require(convert("input-changed", s, out, in, pcm) == AVERROR_INPUT_CHANGED, "input change");
    out->format = AV_SAMPLE_FMT_DBL;
    require(convert("both-changed", s, out, in, pcm) == (AVERROR_INPUT_CHANGED | AVERROR_OUTPUT_CHANGED),
            "both changes");
    in->sample_rate = 48000;
    require(convert("output-changed", s, out, in, pcm) == AVERROR_OUTPUT_CHANGED, "output change");

    av_channel_layout_uninit(&in->ch_layout);
    require(av_channel_layout_custom_init(&in->ch_layout, channels) == 0, "custom layout");
    for (int ch = 0; ch < channels; ch++)
        in->ch_layout.u.map[ch].id = av_channel_layout_channel_from_index(&same->ch_layout, ch);
    av_max_alloc(1);
    int rc = convert("layout-oom", s, NULL, in, pcm);
    av_max_alloc(SIZE_MAX);
    require(rc == AVERROR(ENOMEM) && swr_is_initialized(s), "layout copy failure");
    require(convert("layout-retry", s, NULL, in, pcm) == 0, "custom layout equivalence");
    av_channel_layout_uninit(&in->ch_layout);
    av_channel_layout_default(&in->ch_layout, channels);
    in->sample_rate = -5;
    rc = swr_config_frame(s, same, in);
    printf("invalid-config %d %d\n", rc, swr_is_initialized(s));
    require(rc < 0 && !swr_is_initialized(s), "failed option closes context");
    in->sample_rate = 48000;
    require(convert("retry", s, same, in, pcm) == 0 && same->nb_samples == 193, "successful retry");

    swr_free(&s);
    av_frame_free(&drain);
    av_frame_free(&small);
    av_frame_free(&out);
    av_frame_free(&same);
    av_frame_free(&in);
}

static void allocation_failure(FILE *pcm, int setup)
{
    SwrContext *s = swr_alloc();
    AVFrame *in = audio(AV_SAMPLE_FMT_S16, 48000, 2, 32000);
    AVFrame *out = audio(AV_SAMPLE_FMT_S16, 48000, 2, 0);
    input_pattern(in, 3);
    if (!setup) {
        require(swr_config_frame(s, out, in) == 0 && swr_init(s) == 0, "existing configuration");
    }
    av_max_alloc(16384);
    int rc = convert(setup ? "setup-oom" : "running-oom", s, out, in, pcm);
    av_max_alloc(SIZE_MAX);
    require(rc == AVERROR(ENOMEM) && swr_is_initialized(s) == !setup, "allocation failure lifecycle");
    /* av_frame_get_buffer clears the attempted frame when its allocation fails. */
    av_frame_free(&out);
    out = audio(AV_SAMPLE_FMT_S16, 48000, 2, 0);
    require(convert("oom-retry", s, out, in, pcm) == 0 && out->nb_samples == 32000, "retry after OOM");
    /* A caller-owned frame keeps its buffer when swr_convert cannot queue the remainder. */
    out->nb_samples = 2;
    av_max_alloc(16384);
    rc = convert("queue-oom", s, out, in, pcm);
    av_max_alloc(SIZE_MAX);
    require(rc == AVERROR(ENOMEM) && out->nb_samples == 0 && out->buf[0], "failed sample conversion");
    out->nb_samples = 2;
    require(convert("queue-retry", s, out, in, pcm) == 0 && out->nb_samples == 2, "retry queue");
    swr_free(&s);
    av_frame_free(&out);
    av_frame_free(&in);
}

int main(int argc, char **argv)
{
    require(argc == 2, "output path");
    FILE *pcm = fopen(argv[1], "wb");
    require(pcm != NULL, "open PCM output");
    scenario(pcm, AV_SAMPLE_FMT_S16, 2);
    scenario(pcm, AV_SAMPLE_FMT_S16P, 6);
    allocation_failure(pcm, 0);
    allocation_failure(pcm, 1);
    return fclose(pcm) != 0;
}
