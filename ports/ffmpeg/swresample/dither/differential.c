/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libswresample/swresample_internal.h"

int checked_dither_init(SwrContext *, enum AVSampleFormat, enum AVSampleFormat);
int checked_get_dither(SwrContext *, void *, int, unsigned, enum AVSampleFormat);
typedef void shape_fn(SwrContext *, AudioData *, const AudioData *, const AudioData *, int);
shape_fn checked_noise_shaping_int16, checked_noise_shaping_int32;
shape_fn checked_noise_shaping_float, checked_noise_shaping_double;
static const struct {
    enum AVSampleFormat fmt;
    shape_fn *stock, *checked;
} shapes[] = {
    {AV_SAMPLE_FMT_S16P, swri_noise_shaping_int16, checked_noise_shaping_int16},
    {AV_SAMPLE_FMT_S32P, swri_noise_shaping_int32, checked_noise_shaping_int32},
    {AV_SAMPLE_FMT_FLTP, swri_noise_shaping_float, checked_noise_shaping_float},
    {AV_SAMPLE_FMT_DBLP, swri_noise_shaping_double, checked_noise_shaping_double},
};

static int plans, noises, histories, special;
static int mode, method, hz, input, output, bits;
static void equal_bytes(const char *field, const void *left, const void *right, size_t size)
{
    const uint8_t *a = left, *b = right;
    if (!memcmp(a, b, size)) return;
    for (size_t i = 0; i < size; i++) {
        if (a[i] != b[i]) {
            fprintf(stderr, "%s byte %zu stock=%02x Surface=%02x mode=%d method=%d rate=%d in=%d out=%d bits=%d\n",
                    field, i, a[i], b[i], mode, method, hz, input, output, bits);
            exit(1);
        }
    }
}

static void prepare(SwrContext *s, float gain)
{
    s->out_sample_rate = hz;
    s->dither.output_sample_bits = bits;
    s->dither.method = method;
    s->dither.scale = gain;
}

static void compare_state(const struct DitherContext *a, const struct DitherContext *b)
{
#define FIELD(name) equal_bytes(#name, &a->name, &b->name, sizeof(a->name))
    FIELD(method); FIELD(noise_scale); FIELD(ns_taps); FIELD(ns_scale); FIELD(ns_scale_1);
    FIELD(ns_pos); FIELD(ns_coeffs); FIELD(ns_errors);
#undef FIELD
}

enum { SAMPLES = 104, CHANNELS = 2 };
union Samples { int16_t i16[SAMPLES]; int32_t i32[SAMPLES]; float f32[SAMPLES]; double f64[SAMPLES]; };
static void plane(float *noise, union Samples *data, int layout, int channel)
{
    uint32_t seed = 763 + channel;
    for (int i = 0; i < SAMPLES; i++) {
        seed = 1664525 * seed + 1013904223;
        noise[i] = ((int32_t)seed % 231) / 157.0f;
        switch (layout) {
        case 0: data->i16[i] = (int16_t)seed; break;
        case 1: data->i32[i] = (int32_t)seed; break;
        case 2: data->f32[i] = (int32_t)seed / 2000000000.0f; break;
        case 3: data->f64[i] = (int32_t)seed / 2000000000.0; break;
        }
        if (special && i >= 5 && i <= 10) {
            static const uint32_t f32[] = {0x80000000, 1, 0x7f800000, 0xff800000, 0x7fc12345, 0x7fa54321};
            static const uint64_t f64[] = {UINT64_C(0x8000000000000000), 1, UINT64_C(0x7ff0000000000000),
                                          UINT64_C(0xfff0000000000000), UINT64_C(0x7ff800001234abcd),
                                          UINT64_C(0x7ff54321abcd1234)};
            if (layout == 2) memcpy(&data->f32[i], &f32[i - 5], sizeof(*f32));
            if (layout == 3) memcpy(&data->f64[i], &f64[i - 5], sizeof(*f64));
        }
    }
}

static void shape(SwrContext *a, SwrContext *b, int kind, int inplace)
{
    const int fmt = shapes[kind].fmt, stride = av_get_bytes_per_sample(fmt);
    const int chunks[] = {0, 1, 3, 14, 1, 39, 0, 35};
    union Samples input_planes[CHANNELS], outputs[2][CHANNELS];
    float noises[CHANNELS][SAMPLES];
    AudioData src = {0}, dst = {0}, noise = {0};
    int offset = 0;
    src.ch_count = dst.ch_count = noise.ch_count = CHANNELS;
    for (int ch = 0; ch < CHANNELS; ch++) {
        plane(noises[ch], &input_planes[ch], kind, ch);
        noise.ch[ch] = (uint8_t *)noises[ch];
        if (inplace) {
            outputs[0][ch] = outputs[1][ch] = input_planes[ch];
        } else {
            memset(&outputs[0][ch], 0xc9, sizeof(union Samples));
            outputs[1][ch] = outputs[0][ch];
        }
    }
    for (size_t k = 0; k < sizeof(chunks) / sizeof(*chunks); k++) {
        int count = chunks[k], flags[2];
        a->dither.noise_pos = b->dither.noise_pos = offset + 2;
        for (int side = 0; side < 2; side++) {
            for (int ch = 0; ch < CHANNELS; ch++) {
                dst.ch[ch] = (uint8_t *)&outputs[side][ch] + offset * stride;
                src.ch[ch] = inplace ? dst.ch[ch] : (uint8_t *)&input_planes[ch] + offset * stride;
            }
            feclearexcept(FE_ALL_EXCEPT);
            if (side) shapes[kind].checked(b, &dst, &src, &noise, count);
            else shapes[kind].stock(a, &dst, &src, &noise, count);
            flags[side] = fetestexcept(FE_ALL_EXCEPT);
        }
        equal_bytes("shaping floating exceptions", &flags[0], &flags[1], sizeof(*flags));
        equal_bytes("channel samples", outputs[0], outputs[1], sizeof(outputs[0]));
        compare_state(&a->dither, &b->dither);
        offset += count;
        histories++;
    }
}

int main(void)
{
    const int modes[] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
    const int methods[] = {0,1,2,3,4,64,65,66,67,68,69,70,71};
    const int rates[] = {7600, 8000, 8401, 11025, 16000, 22050, 32000, 37800, 41894, 41895, 44100, 46000, 48000, 96000};
    const int depths[] = {0, 1, 16, 23, 31, 32};
    SwrContext *a = swr_alloc(), *b = swr_alloc();
    if (!a || !b) return 2;
    av_log_set_level(AV_LOG_QUIET);
    for (size_t m = 0; m < sizeof(modes)/sizeof(*modes); m++) {
        mode = modes[m];
        if (fesetround(mode)) return 2;
        for (size_t n = 0; n < sizeof(methods)/sizeof(*methods); n++) {
            method = methods[n];
            for (size_t r = 0; r < sizeof(rates)/sizeof(*rates); r++) {
                hz = rates[r];
                for (input = 0; input <= 4; input++) {
                    for (output = 0; output <= 4; output++) {
                        for (size_t t = 0; t < sizeof(depths)/sizeof(*depths); t++) {
                            bits = depths[t];
                            const float gain = t & 1 ? 0.875f : 1.0f;
                            prepare(a, gain); prepare(b, gain);
                            feclearexcept(FE_ALL_EXCEPT);
                            int ra = swri_dither_init(a, output, input), fa = fetestexcept(FE_ALL_EXCEPT);
                            feclearexcept(FE_ALL_EXCEPT);
                            int rb = checked_dither_init(b, output, input), fb = fetestexcept(FE_ALL_EXCEPT);
                            equal_bytes("init floating exceptions", &fa, &fb, sizeof(fa));
                            equal_bytes("init result", &ra, &rb, sizeof(ra));
                            compare_state(&a->dither, &b->dither);
                            plans++;
                        }
                    }
                }
                if (method > 3 && method <= 64) continue;
                for (int f = 0; f < 4; f++) {
                    input = av_get_packed_sample_fmt(shapes[f].fmt);
                    output = AV_SAMPLE_FMT_U8;
                    bits = 0;
                    prepare(a, 1.0f); prepare(b, 1.0f);
                    if (swri_dither_init(a, output, input) < 0 || checked_dither_init(b, output, input) < 0) return 3;
                    const int lengths[] = {0, 1, 2, 3, 96};
                    for (size_t k = 0; k < sizeof(lengths)/sizeof(*lengths); k++) {
                        union Samples left, right;
                        memset(&left, 0xa5, sizeof(left));
                        right = left;
                        unsigned seed = 0xf79ceeadU * (k + 1);
                        feclearexcept(FE_ALL_EXCEPT);
                        int ra = swri_get_dither(a, &left, lengths[k], seed, shapes[f].fmt);
                        int fa = fetestexcept(FE_ALL_EXCEPT);
                        feclearexcept(FE_ALL_EXCEPT);
                        int rb = checked_get_dither(b, &right, lengths[k], seed, shapes[f].fmt);
                        int fb = fetestexcept(FE_ALL_EXCEPT);
                        equal_bytes("noise floating exceptions", &fa, &fb, sizeof(fa));
                        equal_bytes("noise result", &ra, &rb, sizeof(ra));
                        equal_bytes("noise samples", &left, &right, sizeof(left));
                        noises++;
                    }
                    if (a->dither.method > SWR_DITHER_NS) {
                        shape(a, b, f, 0); shape(a, b, f, 1);
                        if (f >= 2) { special = 1; shape(a, b, f, 0); special = 0; }
                    }
                }
            }
        }
        /* A legal large dither_scale can exceed the integer sample range. */
        for (int f = 0; f < 2; f++) {
            method = SWR_DITHER_TRIANGULAR; hz = 44100; bits = 0;
            input = AV_SAMPLE_FMT_S32; output = AV_SAMPLE_FMT_S16;
            prepare(a, 1000000.0f); prepare(b, 1000000.0f);
            if (swri_dither_init(a, output, input) < 0 || checked_dither_init(b, output, input) < 0) return 3;
            union Samples left = {0}, right = {0};
            feclearexcept(FE_ALL_EXCEPT);
            int ra = swri_get_dither(a, &left, SAMPLES, 123456789, shapes[f].fmt);
            int fa = fetestexcept(FE_ALL_EXCEPT);
            feclearexcept(FE_ALL_EXCEPT);
            int rb = checked_get_dither(b, &right, SAMPLES, 123456789, shapes[f].fmt);
            int fb = fetestexcept(FE_ALL_EXCEPT);
            equal_bytes("large-gain status", &ra, &rb, sizeof(ra));
            equal_bytes("large-gain exceptions", &fa, &fb, sizeof(fa));
            equal_bytes("large-gain integer samples", &left, &right, sizeof(left));
            noises++;
        }
    }
    av_max_alloc(1);
    unsigned char byte = 0;
    int ra = swri_get_dither(a, &byte, 0, 0, AV_SAMPLE_FMT_FLTP);
    int rb = checked_get_dither(b, &byte, 0, 0, AV_SAMPLE_FMT_FLTP);
    if (ra != AVERROR(ENOMEM) || rb != ra) return 1;
    swr_free(&a); swr_free(&b);
    printf("%d init cases, %d seeded noise planes, %d stream-history comparisons, allocation refusal matched\n",
           plans, noises, histories);
    return 0;
}
