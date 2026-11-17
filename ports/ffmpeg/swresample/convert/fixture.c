/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdint.h>
#include <string.h>
#include "libavutil/channel_layout.h"
#include "libavutil/cpu.h"
#include "libavutil/samplefmt.h"
#include "libswresample/audioconvert.h"
#include "libswresample/swresample.h"

enum { CHANNELS = 8, FRAMES = 35, PLANE = CHANNELS * FRAMES * 8 + 64 };

static const uint32_t samples32[] = {
    0, 0x80000000, 0x00000001, 0x807fffff, 0x3f800000, 0xbf800000, 0x3f800001,
    0xbf800001, 0x3f7fffff, 0xbf7fffff, 0x37800000, 0xb7800000,
    0x38400000, 0xb8400000, 0x37c00000, 0xb7c00000, 0x7f800000, 0xff800000,
    0x7fc12345, 0xff812345, 0x7f7fffff, 0xff7fffff, 0x4f000000, 0xcf000000,
    0x38000001, 0xb8000001, 0x3ee56677, 0xbccad345
};

static const uint64_t samples64[] = {
    0, UINT64_C(0x8000000000000000), 1, UINT64_C(0x800fffffffffffff),
    UINT64_C(0x3ff0000000000000), UINT64_C(0xbff0000000000000),
    UINT64_C(0x3ff0000000000001), UINT64_C(0xbff0000000000001),
    UINT64_C(0x3fefffffffffffff), UINT64_C(0xbfefffffffffffff),
    UINT64_C(0x3ef0000000000000), UINT64_C(0xbef0000000000000),
    UINT64_C(0x3f08000000000000), UINT64_C(0xbf08000000000000),
    UINT64_C(0x7ff0000000000000), UINT64_C(0xfff0000000000000),
    UINT64_C(0x7ff8123456789abc), UINT64_C(0xfff0123456789abc),
    UINT64_C(0x7fefffffffffffff), UINT64_C(0xffefffffffffffff),
    UINT64_C(0x41e0000000000000), UINT64_C(0xc1e0000000000000),
    UINT64_C(0x3ff0000010000000), UINT64_C(0xbff0000010000000),
    UINT64_C(0x3810000000000000), UINT64_C(0x3690000000000000),
    UINT64_C(0x3fd23456789abcdf), UINT64_C(0xbfd23456789abcdf)
};

static void put(uint8_t *p, int bytes, uint64_t raw)
{
    if (bytes == 1) { *p = raw; return; }
    if (bytes == 2) { uint16_t v = raw; memcpy(p, &v, 2); return; }
    if (bytes == 4) { uint32_t v = raw; memcpy(p, &v, 4); return; }
    memcpy(p, &raw, 8);
}

static void audio(AudioData *a, uint8_t planes[][PLANE], int fmt, int channels, int offset)
{
    a->fmt = fmt;
    a->bps = av_get_bytes_per_sample(fmt);
    a->planar = channels == 1 || av_sample_fmt_is_planar(fmt);
    a->ch_count = channels;
    for (int c = 0; c < channels; c++)
        a->ch[c] = (a->planar ? planes[c] : planes[0] + c * a->bps) + offset;
}

/* Mode bits select a channel map, unaligned planes, the public API or shared storage. */
int swr_format_fixture(int ifmt, int ofmt, int channels, int len, int mode, int cpu,
                       int round, uint8_t *result, int *flags, int *status)
{
    _Alignas(64) uint8_t input[CHANNELS][PLANE], output[CHANNELS][PLANE];
    static const int rounding[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    int cmap[CHANNELS], rc = 0, total = 0, mapped = mode & 1, offset = mode & 2 ? 8 : 0;
    uint8_t (*destination)[PLANE] = mode & 8 ? input : output;
    AudioData in = {0}, out = {0};
    fenv_t old;
    enum AVSampleFormat packed = av_get_packed_sample_fmt(ifmt);
    memset(input, 0x51, sizeof(input));
    memset(output, 0xa5, sizeof(output));
    audio(&in, input, ifmt, channels, offset);
    audio(&out, destination, ofmt, channels, offset);
    for (int c = 0; c < channels; c++) {
        cmap[c] = c == channels - 1 ? -1 : channels - c - 1;
        for (int n = 0; n < len; n++) {
            unsigned i = n + 11*c;
            uint64_t bits;
            if (packed == AV_SAMPLE_FMT_FLT) {
                bits = samples32[i % (sizeof(samples32) / sizeof(samples32[0]))];
            } else if (packed == AV_SAMPLE_FMT_DBL) {
                bits = samples64[i % (sizeof(samples64) / sizeof(samples64[0]))];
            } else {
                static const uint64_t extrema[] = {0, 1, UINT64_MAX, INT64_MIN, INT64_MAX,
                    INT32_MIN, INT32_MAX, INT16_MIN, INT16_MAX, 127, 128, 255};
                bits = i < sizeof(extrema)/sizeof(extrema[0]) ? extrema[i] :
                        (i * UINT64_C(0x9e3779b97f4a7c15)) ^ (UINT64_C(1) << (i % 64));
            }
            put(in.ch[c] + n * in.bps * (in.planar ? 1 : channels), in.bps, bits);
        }
    }

    av_force_cpu_flags(cpu ? -1 : 0);
    fegetenv(&old);
    if (mode & 4) {
        SwrContext *s = NULL;
        AVChannelLayout layout;
        av_channel_layout_default(&layout, channels);
        rc = swr_alloc_set_opts2(&s, &layout, ofmt, 48000, &layout, ifmt, 48000, 0, NULL);
        if (rc >= 0 && mapped) rc = swr_set_channel_mapping(s, cmap);
        if (rc >= 0) rc = swr_init(s);
        fesetround(rounding[round]);
        feclearexcept(FE_ALL_EXCEPT);
        if (rc >= 0) rc = swr_convert(s, out.ch, len, (const uint8_t **)in.ch, len);
        *flags = fetestexcept(FE_ALL_EXCEPT);
        swr_free(&s);
        av_channel_layout_uninit(&layout);
    } else {
        AudioConvert *ac = swri_audio_convert_alloc(ofmt, ifmt, channels, mapped ? cmap : NULL, 0);
        if (mapped && channels > 1 && out.planar) out.ch[0] = NULL;
        fesetround(rounding[round]);
        feclearexcept(FE_ALL_EXCEPT);
        rc = ac ? swri_audio_convert(ac, &out, &in, len) : -1;
        *flags = fetestexcept(FE_ALL_EXCEPT);
        swri_audio_convert_free(&ac);
    }
    fesetenv(&old);
    *status = rc;
    if (rc < 0) return rc;
    for (int c = 0; c < (out.planar ? channels : 1); c++) {
        size_t n = offset + (size_t)len * out.bps * (out.planar ? 1 : channels) + 8;
        memcpy(result + total, destination[c], n);
        total += n;
    }
    return total;
}
