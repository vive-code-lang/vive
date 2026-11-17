/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Observe public return codes, timestamps, delay and actual sample bytes across
 * fixed-rate queues, compensation, silence generation and partial discards. */
#include <assert.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "../test_rounding.h"
#include "libavutil/opt.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/samplefmt.h"
#include "libswresample/swresample.h"

static void put_value(int64_t value)
{
    for (int b = 0; b < 8; ++b)
        putchar((uint64_t)value >> (8*b));
}

static SwrContext *open_stream(int input_rate, int output_rate, enum AVSampleFormat fmt, int mode)
{
    AVChannelLayout stereo = AV_CHANNEL_LAYOUT_STEREO;
    SwrContext *s = NULL;
    assert(swr_alloc_set_opts2(&s, &stereo, fmt, output_rate, &stereo, fmt, input_rate, 0, NULL) == 0);
    if (mode) {
        assert(av_opt_set_double(s, "min_comp", 0.00001, 0) == 0);
        assert(av_opt_set_double(s, "min_hard_comp", 0.125, 0) == 0);
        assert(av_opt_set_double(s, "max_soft_comp", mode == 1 ? 0.01 : -22.5, 0) == 0);
        /* At 48 kHz this produces 1,920,000,000 samples, within the public
         * int compensation distance even under directed rounding. */
        assert(av_opt_set_double(s, "comp_duration", mode == 3 ? 40000.0 : 0.21, 0) == 0);
    }
    assert(swr_init(s) == 0);
    return s;
}

static void snapshot(SwrContext *s)
{
    put_value(swr_next_pts(s, INT64_MIN));
    put_value(swr_get_delay(s, 48000));
    put_value(swr_get_delay(s, -1000));
    put_value(swr_get_out_samples(s, 17));
    put_value(swr_get_out_samples(s, -1));
}

static int record_pcm = 1;

static void transfer(SwrContext *s, const uint8_t *const *input, int n, int cap, int width)
{
    uint8_t bytes[8192];
    uint8_t *out[] = { bytes };
    assert(cap * width * 2 <= sizeof(bytes));
    memset(bytes, 0x9c, sizeof(bytes));
    int got = swr_convert(s, out, cap, input, n);
    put_value(got);
    assert(got >= 0 && got <= cap);
    if (record_pcm)
        assert(fwrite(bytes, width * 2, got, stdout) == (size_t)got);
    snapshot(s);
}

static void queue(int fmt)
{
    int width = av_get_bytes_per_sample(fmt);
    uint8_t bytes[2048];
    const uint8_t *in[] = { bytes };
    for (size_t i = 0; i < sizeof(bytes); ++i)
        bytes[i] = (uint8_t)(i*73 + i/17);
    SwrContext *s = open_stream(48000, 48000, fmt, 0);
    put_value(swr_set_compensation(NULL, 0, 17));
    put_value(swr_set_compensation(s, 1, 0));
    put_value(swr_set_compensation(s, 0, -1));
    put_value(swr_next_pts(s, -153612));
    transfer(s, in, 29, 0, width);
    transfer(s, in, 97, 11, width);
    transfer(s, in, 5, 77, width);
    put_value(swr_drop_output(s, 5));
    put_value(swr_inject_silence(s, 17003));
    transfer(s, in, 3, 83, width);
    put_value(swr_drop_output(s, 17098));
    transfer(s, in, 189, 19, width);
    transfer(s, in, 513 / width, 201, width);
    for (int i = 0; i < 4; ++i) transfer(s, NULL, 0, 397, width);
    put_value(swr_drop_output(s, -1));
    put_value(swr_inject_silence(s, 0));
    put_value(swr_inject_silence(s, -1));
    swr_free(&s);
}

static void timing(int mode)
{
    int16_t samples[512];
    const uint8_t *in[] = { (const uint8_t *)samples };
    for (size_t i = 0; i < sizeof(samples)/sizeof(*samples); ++i)
        samples[i] = (int16_t)(91*i + 5);
    SwrContext *s = open_stream(44100, 48000, AV_SAMPLE_FMT_S16, mode);
    const int64_t times[] = { -3003, 41333, 7300000, 7800000, 956211, -19277281,
                              310000000, 310458610, -180000000, 0 };
    for (size_t i = 0; i < sizeof(times)/sizeof(*times); ++i) {
        put_value(swr_next_pts(s, times[i]));
        transfer(s, in, 113 + i, 173, 2);
    }
    for (int i = 0; i < 3; ++i) transfer(s, NULL, 0, 81, 2);
    swr_free(&s);
}

static void format_matrix(void)
{
    const AVChannelLayout layouts[] = { AV_CHANNEL_LAYOUT_MONO, AV_CHANNEL_LAYOUT_STEREO, AV_CHANNEL_LAYOUT_5POINT1 };
    int map[] = { 1, 0 };
    for (int input = 0; input < AV_SAMPLE_FMT_NB; ++input) {
        for (int output = 0; output < AV_SAMPLE_FMT_NB; ++output) {
            for (int shape = 0; shape < 4; ++shape) {
                const AVChannelLayout *in_layout = &layouts[shape == 2 ? 2 : 1];
                const AVChannelLayout *out_layout = &layouts[shape == 3 ? 0 : 1];
                int rate = shape == 1 || shape == 2 ? 32000 : 48000;
                SwrContext *s = NULL;
                int ret = swr_alloc_set_opts2(&s, out_layout, output, rate, in_layout, input, 48000, 0, NULL);
                assert(!ret);
                if (shape == 3) put_value(swr_set_channel_mapping(s, map));
                if (shape == 1) assert(av_opt_set_int(s, "first_pts", -9, 0) == 0);
                ret = swr_init(s);
                put_value(ret);
                if (ret < 0) {
                    swr_free(&s);
                    continue;
                }
                put_value(swr_set_channel_mapping(s, NULL));
                uint8_t *in[8] = { 0 }, *out[8] = { 0 };
                int size = av_samples_alloc(in, NULL, in_layout->nb_channels, 85, input, 1);
                assert(size > 0 && av_samples_alloc(out, NULL, out_layout->nb_channels, 97, output, 1) > 0);
                int unit = av_get_bytes_per_sample(input);
                int fmt = av_get_packed_sample_fmt(input);
                for (int i = 0; i < size / unit; ++i) {
                    uint8_t *p = in[0] + i * unit;
                    if (fmt == AV_SAMPLE_FMT_FLT) {
                        float x = (float)((i % 17) - 9) / 16;
                        memcpy(p, &x, 4);
                    } else if (fmt == AV_SAMPLE_FMT_DBL) {
                        double x = (double)((i % 17) - 9) / 16;
                        memcpy(p, &x, 8);
                    } else {
                        for (int j = 0; j < unit; ++j) p[j] = i * 17 + j * 9;
                    }
                }
                ret = swr_convert(s, out, 97, (const uint8_t *const *)in, 85);
                put_value(ret);
                int planes = av_sample_fmt_is_planar(output) ? out_layout->nb_channels : 1;
                size_t width = av_get_bytes_per_sample(output) * out_layout->nb_channels / planes;
                if (ret > 0)
                    for (int i = 0; i < planes; ++i)
                        assert(fwrite(out[i], width, ret, stdout) == (size_t)ret);
                snapshot(s);
                swr_close(s);
                put_value(swr_is_initialized(s));
                put_value(swr_init(s));
                av_freep(&in[0]);
                av_freep(&out[0]);
                swr_free(&s);
                assert(!s);
            }
        }
    }
}

static void setup_controls(void)
{
    AVChannelLayout stereo = AV_CHANNEL_LAYOUT_STEREO;
    const int formats[] = { AV_SAMPLE_FMT_U8P, AV_SAMPLE_FMT_S16P, AV_SAMPLE_FMT_S32P,
                            AV_SAMPLE_FMT_FLTP, AV_SAMPLE_FMT_DBLP, AV_SAMPLE_FMT_S64P };
    for (int force = 0; force <= 1; ++force) {
        for (size_t i = 0; i < sizeof(formats)/sizeof(*formats); ++i) {
            if (force && formats[i] == AV_SAMPLE_FMT_S64P) continue;
            SwrContext *s = NULL;
            assert(swr_alloc_set_opts2(&s, &stereo, AV_SAMPLE_FMT_S16, 48000,
                                       &stereo, AV_SAMPLE_FMT_S16, 48000, 0, NULL) == 0);
            assert(av_opt_set_sample_fmt(s, "internal_sample_fmt", formats[i], 0) == 0);
            assert(av_opt_set_int(s, "flags", force ? SWR_FLAG_RESAMPLE : 0, 0) == 0);
            assert(av_opt_set_int(s, "first_pts", -79, 0) == 0);
            assert(av_opt_set_double(s, "async", 12.5, 0) == 0);
            int ret = swr_init(s);
            put_value(ret);
            put_value(swr_is_initialized(s));
            if (!ret) snapshot(s);
            put_value(av_opt_set_int(s, "osr", 0, 0));
            put_value(swr_init(s));
            put_value(swr_is_initialized(s));
            if (formats[i] == AV_SAMPLE_FMT_S64P)
                assert(av_opt_set_sample_fmt(s, "internal_sample_fmt", AV_SAMPLE_FMT_FLTP, 0) == 0);
            put_value(av_opt_set_int(s, "osr", 32000, 0));
            ret = swr_init(s);
            put_value(ret);
            if (!ret) snapshot(s);
            swr_free(&s);
        }
    }
    SwrContext *s = NULL;
    assert(swr_alloc_set_opts2(&s, &stereo, AV_SAMPLE_FMT_S16, 32000, &stereo,
                               AV_SAMPLE_FMT_S16, 48000, 0, NULL) == 0);
    put_value(av_opt_set_int(s, "resampler", SWR_ENGINE_SOXR, 0));
    int ret = swr_init(s);
    put_value(ret);
    if (!ret) snapshot(s);
    swr_free(&s);
}

static void invalid_options(void)
{
    AVChannelLayout stereo = AV_CHANNEL_LAYOUT_STEREO;
    AVChannelLayout unknown = { .order = AV_CHANNEL_ORDER_UNSPEC, .nb_channels = 65 };
    SwrContext *s = NULL;
    put_value(swr_set_channel_mapping(NULL, NULL));
    put_value(swr_alloc_set_opts2(&s, &stereo, AV_SAMPLE_FMT_NONE, 44100,
                                 &stereo, AV_SAMPLE_FMT_S16, 48000, 0, NULL));
    if (s) put_value(swr_init(s));
    put_value(swr_alloc_set_opts2(&s, &unknown, AV_SAMPLE_FMT_S16, 44100,
                                 &stereo, AV_SAMPLE_FMT_S16, 48000, 0, NULL));
    put_value(!!s);
    swr_free(&s);
    s = swr_alloc();
    assert(s);
    put_value(swr_convert(s, NULL, 0, NULL, 0));
    put_value(swr_init(s));
    swr_free(&s);
}

int main(int argc, char **argv)
{
    choose_test_rounding();
    if (argc == 2 && !strcmp(argv[1], "clock")) {
        record_pcm = 0;
        av_log_set_level(AV_LOG_QUIET);
        for (int mode = 0; mode < 4; ++mode)
            timing(mode);
        return ferror(stdout);
    }
    if (argc == 2 && !strcmp(argv[1], "unsupported-filter")) {
        AVChannelLayout stereo = AV_CHANNEL_LAYOUT_STEREO;
        SwrContext *s = NULL;
        av_log_set_level(AV_LOG_QUIET);
        assert(swr_alloc_set_opts2(&s, &stereo, AV_SAMPLE_FMT_S16, 32000, &stereo,
                                   AV_SAMPLE_FMT_S16, 48000, 0, NULL) == 0);
        assert(av_opt_set_sample_fmt(s, "internal_sample_fmt", AV_SAMPLE_FMT_S64P, 0) == 0);
        assert(swr_init(s) == AVERROR(EINVAL));
        assert(!swr_is_initialized(s));
        assert(av_opt_set_sample_fmt(s, "internal_sample_fmt", AV_SAMPLE_FMT_FLTP, 0) == 0);
        assert(swr_init(s) == 0);
        swr_free(&s);
        return 0;
    }
    av_log_set_level(AV_LOG_QUIET);
    invalid_options();
    setup_controls();
    format_matrix();
    queue(AV_SAMPLE_FMT_U8);
    queue(AV_SAMPLE_FMT_S16);
    for (int mode = 0; mode < 3; ++mode) timing(mode);
    return ferror(stdout);
}
