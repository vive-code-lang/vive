/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/channel_layout.h"
#include "libavutil/opt.h"
#include "libavutil/samplefmt.h"
#include "libswresample/swresample.h"
#include "libswresample/swresample_internal.h"

static void require(int result, const char *where)
{
    if (!result) {
        fprintf(stderr, "failed: %s\n", where);
        exit(1);
    }
}

enum { chunk = 277, room = 1024, channels = 2 };
typedef union Samples {
    int16_t i16[room];
    int32_t i32[room];
    float f32[room];
    double f64[room];
} Samples;

static void fill(Samples *plane, enum AVSampleFormat fmt, int start, int ch, int count)
{
    for (int i = 0; i < count; i++) {
        int val = ((((i + start) * 109 + ch * 2501) % 31007) - 15503);
        switch (fmt) {
        case AV_SAMPLE_FMT_S16P: plane->i16[i] = (int16_t)val; break;
        case AV_SAMPLE_FMT_S32P: plane->i32[i] = val * 65536; break;
        case AV_SAMPLE_FMT_FLTP: plane->f32[i] = val / 16384.f; break;
        case AV_SAMPLE_FMT_DBLP: plane->f64[i] = val / 16384.; break;
        default: abort();
        }
    }
}

static int run(SwrContext *s, uint8_t **out, int capacity, const uint8_t **in, int count,
               int width, FILE *pcm, int rate)
{
    int64_t before = swr_get_delay(s, rate);
    int limit = swr_get_out_samples(s, count);
    int produced = swr_convert(s, out, capacity, in, count);
    require(produced >= 0 && produced <= capacity && produced <= limit, "output bound");
    printf("%d/%d %d %lld %d %lld %lld\n", count, capacity, produced, (long long)before, limit,
           (long long)swr_get_delay(s, rate), (long long)swr_get_delay(s, 1000000));
    /* Canonical interleaving lets clients consume PCM with different buffer sizes. */
    for (int i = 0; i < produced; i++)
        for (int ch = 0; ch < channels; ch++)
            require(fwrite(out[ch] + i * width, (size_t)width, 1, pcm) == 1, "write samples");
    return produced;
}

static void scenario(enum AVSampleFormat fmt, int in_rate, int out_rate, int cheby,
                     double precision, double cutoff, int window, FILE *pcm)
{
    AVChannelLayout layout = AV_CHANNEL_LAYOUT_STEREO;
    struct SwrContext *s = NULL;
    Samples source[channels] = {0}, target[channels];
    const uint8_t *in[channels] = {(const uint8_t *)&source[0], (const uint8_t *)&source[1]};
    uint8_t *out[channels] = {(uint8_t *)&target[0], (uint8_t *)&target[1]};
    int width = av_get_bytes_per_sample(fmt);
    require(swr_alloc_set_opts2(&s, &layout, fmt, out_rate, &layout, fmt, in_rate, 0, NULL) == 0,
            "allocate context");
    require(av_opt_set(s, "resampler", "soxr", 0) == 0, "select soxr");
    require(av_opt_set_sample_fmt(s, "tsf", fmt, 0) == 0, "internal sample format");
    require(av_opt_set_int(s, "cheby", cheby, 0) == 0, "cheby");
    require(av_opt_set_double(s, "precision", precision, 0) == 0, "precision");
    require(av_opt_set_double(s, "cutoff", cutoff, 0) == 0, "cutoff");
    require(swr_init(s) == 0, "initialize soxr");
    printf("fmt %d %d %d %d %.2f %.5f\n", fmt, in_rate, out_rate, cheby, precision, cutoff);
    int total = 0;
    for (int part = 0, start = 0; part < 27; part++) {
        int n = part % 4 ? chunk : 17;
        int cap = window == room || part % 4 ? window : 1;
        if (window != room && part == 0)
            cap = 0;
        for (int ch = 0; ch < channels; ch++)
            fill(source + ch, fmt, start, ch, n);
        total += run(s, out, cap, in, n, width, pcm, out_rate);
        start += n;
    }
    int result;
    do {
        result = run(s, out, window, NULL, 0, width, pcm, out_rate);
        total += result;
    } while (result != 0);
    require(total > 1000 && run(s, out, 1, NULL, 0, width, pcm, out_rate) == 0, "end of stream");
    require(swr_set_compensation(s, 7, 99) < 0, "soxr compensation unsupported");
    swr_free(&s);
}

static void engine_errors(void)
{
    const struct Resampler *r = &swri_soxr_resampler;
    enum AVSampleFormat formats[] = { AV_SAMPLE_FMT_S16, AV_SAMPLE_FMT_S16P, AV_SAMPLE_FMT_S32,
        AV_SAMPLE_FMT_S32P, AV_SAMPLE_FMT_FLT, AV_SAMPLE_FMT_FLTP, AV_SAMPLE_FMT_DBL, AV_SAMPLE_FMT_DBLP };
    struct ResampleContext *state = NULL;
    for (size_t i = 0; i < sizeof(formats) / sizeof(formats[0]); i++) {
        state = r->init(state, 32000, 48000, 32, 10, 1, 0, formats[i],
                        SWR_FILTER_TYPE_KAISER, 9, 20, 0, 0);
        require(state != NULL, "supported soxr datatype");
    }
    state = r->init(state, 32000, 48000, 32, 10, 1, 0, AV_SAMPLE_FMT_U8,
                    SWR_FILTER_TYPE_KAISER, 9, 20, 0, 0);
    printf("unmapped type %d\n", state != NULL);
    r->free(&state);
    state = r->init(NULL, 32000, 48000, 32, 10, 1, 0, AV_SAMPLE_FMT_FLTP,
                    SWR_FILTER_TYPE_KAISER, 9, 20, 0, 0);
    float source[16] = { 1 }, target[16] = { 0 };
    AudioData in = { .ch = { (uint8_t *)source, (uint8_t *)source }, .ch_count = 1 };
    AudioData out = { .ch = { (uint8_t *)target, (uint8_t *)target }, .ch_count = 1 };
    int consumed;
    require(r->multiple_resample(state, &out, 16, &in, 16, &consumed) >= 0, "set engine channels");
    in.ch_count = 2;
    int rc = r->multiple_resample(state, &out, 16, &in, 16, &consumed);
    printf("channel change %d %d\n", rc, consumed);
    in.ch_count = 1;
    rc = r->multiple_resample(state, &out, 16, &in, 16, &consumed);
    printf("channel retry %d %d\n", rc, consumed);
    r->free(&state);
    require(state == NULL, "destroy engine");
    rc = r->multiple_resample(state, &out, 16, &in, 16, &consumed);
    printf("missing engine %d %d\n", rc, consumed);
    require(rc < 0 && consumed == 0, "failed engine consumes no input");
}

static void first_buffered(FILE *pcm, int hold)
{
    const AVChannelLayout mono = AV_CHANNEL_LAYOUT_MONO;
    SwrContext *s = NULL;
    double source[4096], output[8192];
    const uint8_t *in[] = { (uint8_t *)source };
    uint8_t *out[] = { (uint8_t *)output };
    for (int i = 0; i < 4096; i++) source[i] = (i % 141) * 0.005;
    require(swr_alloc_set_opts2(&s, &mono, AV_SAMPLE_FMT_DBLP, 44100, &mono, AV_SAMPLE_FMT_DBLP,
                                48000, 0, NULL) == 0, "buffered context");
    require(av_opt_set(s, "resampler", "soxr", 0) == 0 && swr_init(s) == 0, "buffered engine");
    int first = swr_convert(s, out, hold ? 0 : 8192, in, 4096);
    require(first >= 0 && (!hold || !first), "buffered input");
    require(fwrite(output, sizeof(double), first, pcm) == (size_t)first, "buffered first output");
    int bound = swr_get_out_samples(s, 0);
    int64_t delay = swr_get_delay(s, 44100);
    int remaining = swr_convert(s, out, 8192, NULL, 0);
    require(remaining > 0 && remaining <= bound && llabs(delay - remaining) <= 1,
            "buffered delay and upper bound must include pending input");
    require(fwrite(output, sizeof(double), remaining, pcm) == (size_t)remaining, "buffered tail output");
    printf("buffered %d %d %lld %d\n", first, bound, (long long)delay, remaining);
    swr_free(&s);
}

#include "../test_rounding.h"

int main(int argc, char **argv)
{
    choose_test_rounding();
    require(argc == 3 || argc == 4, "PCM and S16 output paths");
    FILE *pcm = fopen(argv[1], "wb");
    FILE *dithered = fopen(argv[2], "wb");
    require(pcm && dithered, "open output");
    if (argc == 4) {
        if (!strcmp(argv[3], "hold") || !strcmp(argv[3], "roomy")) {
            first_buffered(pcm, !strcmp(argv[3], "hold"));
        } else {
            int window = atoi(argv[3]);
            require(window > 0 && window <= room, "output window");
            scenario(AV_SAMPLE_FMT_DBLP, 22050, 48000, 1, 28, 0.92, window, pcm);
        }
    } else {
        engine_errors();
        scenario(AV_SAMPLE_FMT_FLTP, 48000, 44100, 0, 20, 0, room, pcm);
        scenario(AV_SAMPLE_FMT_DBLP, 22050, 48000, 1, 28, 0.92, room, pcm);
        scenario(AV_SAMPLE_FMT_S32P, 48000, 32000, 0, 17.5, 0.7, room, pcm);
        scenario(AV_SAMPLE_FMT_S16P, 32000, 44100, 1, 28, 0.999, room, dithered);
    }
    return fclose(pcm) != 0 || fclose(dithered) != 0;
}
