/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Public API fixture linked independently against stock and checked FFmpeg. */
#include <stdint.h>
#include <string.h>
#include <fenv.h>
#include <limits.h>
#include "libavutil/channel_layout.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include "libswresample/swresample.h"

int probe_rounding(int mode)
{
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    return fesetround(modes[mode]);
}

int probe_init_limit(int mode, unsigned limit, int *retry)
{
    const enum AVSampleFormat formats[] = { AV_SAMPLE_FMT_S16P, AV_SAMPLE_FMT_S32P,
                                             AV_SAMPLE_FMT_FLTP, AV_SAMPLE_FMT_DBLP };
    AVChannelLayout layout = AV_CHANNEL_LAYOUT_7POINT1;
    enum AVSampleFormat fmt = formats[mode];
    SwrContext *s = NULL;
    double matrix[64];
    int rc = swr_alloc_set_opts2(&s, &layout, fmt, 44100, &layout, fmt, 44100, 0, NULL);
    for (unsigned i = 0; i < 64; i++) matrix[i] = (i % 9 == 0) ? .9 : .01;
    if (rc >= 0) rc = av_opt_set_sample_fmt(s, "internal_sample_fmt", fmt, 0);
    if (rc >= 0) rc = swr_set_matrix(s, matrix, 8);
    if (rc >= 0) {
        av_max_alloc(limit);
        rc = swr_init(s);
        av_max_alloc(INT_MAX);
        *retry = swr_init(s);
    } else {
        *retry = rc;
    }
    swr_free(&s);
    return rc;
}

int probe_matrix(const char *from, const char *to, int encoding, double center,
                 double surround, double lfe, double maximum, double volume,
                 double *dst, int stride)
{
    AVChannelLayout in = {0}, out = {0};
    av_log_set_level(AV_LOG_QUIET);
    int err = av_channel_layout_from_string(&in, from);
    if (err >= 0) err = av_channel_layout_from_string(&out, to);
    if (err >= 0)
        err = swr_build_matrix2(&in, &out, center, surround, lfe, maximum,
                                volume, dst, stride, encoding, NULL);
    av_channel_layout_uninit(&in);
    av_channel_layout_uninit(&out);
    return err;
}

int probe_samples(const char *from, const char *to, int mode, const double *weights,
                  const uint8_t *input, uint8_t *output, int frames, int alias)
{
    const enum AVSampleFormat formats[] = { AV_SAMPLE_FMT_S16P, AV_SAMPLE_FMT_S32P,
                                             AV_SAMPLE_FMT_FLTP, AV_SAMPLE_FMT_DBLP };
    AVChannelLayout in = {0}, out = {0};
    SwrContext *s = NULL;
    const uint8_t *inputs[64];
    uint8_t *outputs[64];
    enum AVSampleFormat fmt = formats[mode];
    unsigned width = av_get_bytes_per_sample(fmt);
    int ret = av_channel_layout_from_string(&in, from);
    if (ret >= 0) ret = av_channel_layout_from_string(&out, to);
    if (ret >= 0) ret = swr_alloc_set_opts2(&s, &out, fmt, 44100, &in, fmt, 44100, 0, NULL);
    if (ret >= 0) ret = av_opt_set_sample_fmt(s, "internal_sample_fmt", fmt, 0);
    if (ret >= 0 && weights) ret = swr_set_matrix(s, weights, in.nb_channels);
    if (ret >= 0) ret = swr_init(s);
    if (ret >= 0) {
        for (int i = 0; i < in.nb_channels; i++)
            inputs[i] = input + i*frames*width;
        for (int i = 0; i < out.nb_channels; i++)
            outputs[i] = alias ? (uint8_t *)inputs[(alias == 2 || alias == 3 ? 2 : 0) + i] +
                                 (alias >= 3 ? width : 0) :
                                 output + i*frames*width;
        ret = swr_convert(s, outputs, frames, inputs, frames);
        if (alias && ret >= 0)
            for (int i = 0; i < out.nb_channels; i++)
                memcpy(output + i*frames*width, outputs[i], ret*width);
    }
    swr_free(&s);
    av_channel_layout_uninit(&in);
    av_channel_layout_uninit(&out);
    return ret;
}
