/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <fenv.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/mem.h"
#include "libswresample/resample.h"

static void emit(int value)
{
    assert(fwrite(&value, sizeof value, 1, stdout) == 1);
}

static void state(const ResampleContext *c)
{
    emit(c->index);
    emit(c->frac);
    emit(c->dst_incr);
    emit(c->dst_incr_div);
    emit(c->dst_incr_mod);
    emit(c->compensation_distance);
}

static void run(enum AVSampleFormat fmt, int taps, int shift, int interpolate)
{
    const struct Resampler *r = &swri_resampler;
    ResampleContext *c = r->init(NULL, 44100, 48000, taps, shift, interpolate, .97, fmt,
                                 SWR_FILTER_TYPE_CUBIC, 9., 20., 0, 0);
    assert(c);
    const int width = c->felem_size;
    AudioData src = {.planar = 1, .ch_count = 3, .bps = width, .fmt = fmt};
    AudioData dst = src, head = src;
    assert(swri_realloc_audio(&src, 128) >= 0 && swri_realloc_audio(&dst, 64) >= 0);
    for (int ch = 0; ch < src.ch_count; ch++) {
        for (int i = 0; i < src.count; i++) {
            const int sample = (i * 1007 + ch * 3359) % 27773 - 12623;
            switch (fmt) {
            case AV_SAMPLE_FMT_S16P: ((int16_t *)src.ch[ch])[i] = sample; break;
            case AV_SAMPLE_FMT_S32P: ((int32_t *)src.ch[ch])[i] = sample * 23617; break;
            case AV_SAMPLE_FMT_FLTP: ((float *)src.ch[ch])[i] = sample / 16384.f; break;
            case AV_SAMPLE_FMT_DBLP: ((double *)src.ch[ch])[i] = sample / 16384.; break;
            default: assert(0);
            }
        }
    }
    int start = 137, buffered = 0;
    const int early[] = {0, 1, 2, 4, 13, 37};
    for (unsigned i = 0; i < sizeof early / sizeof *early; i++) {
        emit(r->invert_initial_buffer(c, &head, &src, early[i], &start, &buffered));
        emit(start);
        emit(buffered);
        state(c);
        if (head.data)
            for (int ch = 0; ch < head.ch_count; ch++)
                assert(fwrite(head.ch[ch], width, 2 * c->filter_length + 1, stdout)
                       == 2 * c->filter_length + 1);
    }
    assert(c->index >= 0);
    const int capacities[] = {0, 1, 7, 3, 21, 1, 41, 9};
    for (unsigned i = 0; i < sizeof capacities / sizeof *capacities; i++) {
        if (i == 1) emit(r->set_compensation(c, -2, 9));
        if (i == 5) emit(r->set_compensation(c, 1, 12));
        int used = -1;
        for (int ch = 0; ch < dst.ch_count; ch++)
            memset(dst.ch[ch], 0xa5, 64 * width);
        const int written = r->multiple_resample(c, &dst, capacities[i], &src, i == 3 ? 1 : 96, &used);
        emit(written);
        emit(used);
        state(c);
        /* Success defines the returned frames. A refusal may already have
         * modified the caller's requested output window. Stock x86 S16
         * kernels also store a SIMD lane in their private trailing padding. */
        const int observed = written < 0 ? capacities[i] : written;
        assert(observed <= capacities[i]);
        for (int ch = 0; ch < dst.ch_count; ch++) {
            assert(fwrite(dst.ch[ch], width, observed, stdout) == (size_t)observed);
#ifdef CHECK_UNUSED_OUTPUT
            for (int j = observed * width; j < 64 * width; j++)
                assert(dst.ch[ch][j] == 0xa5);
#endif
        }
    }
    struct SwrContext s = {.resample = c, .in_buffer = src, .in_buffer_index = 4, .in_buffer_count = 17};
    emit(r->flush(&s));
    emit(s.in_buffer_count);
    for (int ch = 0; ch < src.ch_count; ch++)
        assert(fwrite(s.in_buffer.ch[ch], width, s.in_buffer_count + 4, stdout) == s.in_buffer_count + 4);
    r->free(&c);
    av_free(head.data);
    av_free(dst.data);
    av_free(s.in_buffer.data);
}

int main(int argc, char **argv)
{
    if (argc == 5) {
        const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
        const int rounding = atoi(argv[4]);
        assert(rounding >= 0 && rounding < 4 && fesetround(modes[rounding]) == 0);
        run(atoi(argv[2]) == 4 ? AV_SAMPLE_FMT_FLTP : AV_SAMPLE_FMT_DBLP,
            atoi(argv[1]), 3, atoi(argv[3]));
    } else {
        assert(argc == 1);
        for (int fmt = AV_SAMPLE_FMT_S16P; fmt <= AV_SAMPLE_FMT_DBLP; fmt++)
            for (int mode = 0; mode < 3; mode++)
                run(fmt, mode ? 14 : 0, mode ? 3 : 0, mode == 2);
    }
    return ferror(stdout) != 0;
}
