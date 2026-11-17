/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libswresample/resample.h"
#include "libavutil/mem.h"
#include <fenv.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>

static void snapshot(ResampleContext *c)
{
    int fields[] = {
        c->format, c->filter_shift, c->felem_size, c->filter_length, c->filter_alloc,
        c->phase_count, c->phase_count_compensation, c->src_incr, c->dst_incr, c->ideal_dst_incr,
        c->dst_incr_div, c->dst_incr_mod, c->compensation_distance, c->frac, c->index,
        fegetround(), fetestexcept(FE_ALL_EXCEPT)
    };
    size_t bytes = (size_t)(c->phase_count + 1) * c->filter_alloc * c->felem_size;
    fwrite(fields, sizeof(fields), 1, stdout);
    fwrite(&c->factor, sizeof(c->factor), 1, stdout);
    fwrite(c->filter_bank, 1, bytes, stdout);
}

static int refusals(void)
{
    const size_t caps[] = { 1, 255, 511, 2047, 65535 };
    for (size_t i = 0; i < sizeof(caps)/sizeof(caps[0]); i++) {
        ResampleContext *c;
        int status;
        av_max_alloc(caps[i]);
        c = swri_resampler.init(NULL, 44100, 48000, 32, 10, 1, 0.97, AV_SAMPLE_FMT_DBLP,
                                SWR_FILTER_TYPE_KAISER, 9, 0, 0, 1);
        status = !!c;
        fwrite(&status, sizeof(status), 1, stdout);
        swri_resampler.free(&c);
    }
    av_max_alloc(INT_MAX);
    ResampleContext *c = swri_resampler.init(NULL, 3, 2, 12, 5, 1, 1, AV_SAMPLE_FMT_S16P,
                                              SWR_FILTER_TYPE_CUBIC, 9, 0, 0, 1);
    if (!c)
        return 3;
    av_max_alloc(16);
    int ret = swri_resampler.set_compensation(c, 3, 100);
    fwrite(&ret, sizeof(ret), 1, stdout);
    snapshot(c);
    av_max_alloc(INT_MAX);
    ret = swri_resampler.set_compensation(c, 3, 100);
    fwrite(&ret, sizeof(ret), 1, stdout);
    snapshot(c);
    swri_resampler.free(&c);
    /* Coprime clock increments exceed the largest exact FFmpeg clock. */
    c = swri_resampler.init(NULL, INT_MAX, 2000000001, 4, 6, 0, 1, AV_SAMPLE_FMT_FLTP,
                            SWR_FILTER_TYPE_KAISER, 9, 0, 0, 0);
    ret = !!c;
    fwrite(&ret, sizeof(ret), 1, stdout);
    swri_resampler.free(&c);
    return ferror(stdout) ? 6 : 0;
}

static int one(int argc, char **argv)
{
    int in, out, taps, shift, exact, fmt, type, compensate;
    double cutoff, beta;
    ResampleContext *c;
    int ret, reused;
    uintptr_t original;
    uint8_t mark;
    if (argc == 2 && !strcmp(argv[1], "refusals"))
        return refusals();
    if (argc != 11)
        return 2;
    in = atoi(argv[1]); out = atoi(argv[2]); taps = atoi(argv[3]); shift = atoi(argv[4]);
    exact = atoi(argv[5]); fmt = atoi(argv[6]); type = atoi(argv[7]);
    cutoff = strtod(argv[8], NULL); beta = strtod(argv[9], NULL); compensate = atoi(argv[10]);
    c = swri_resampler.init(NULL, out, in, taps, shift, 1, cutoff, fmt, type, beta, 0, 0, exact);
    if (!c)
        return 3;
    snapshot(c);
    original = (uintptr_t)c->filter_bank;
    c->filter_bank[0] ^= 0xa5;
    mark = c->filter_bank[0];
    c = swri_resampler.init(c, out, in, taps, shift, 1, cutoff, fmt, type, beta, 0, 0, exact);
    if (!c)
        return 4;
    reused = original == (uintptr_t)c->filter_bank && mark == c->filter_bank[0];
    fwrite(&reused, sizeof(reused), 1, stdout);
    if (compensate) {
        ret = swri_resampler.set_compensation(c, 5, 100);
        fwrite(&ret, sizeof(ret), 1, stdout);
        if (ret < 0)
            return 5;
        snapshot(c);
    }
    c = swri_resampler.init(c, out, in, taps + 4, shift, 1, cutoff, fmt, type, beta, 0, 0, exact);
    if (!c)
        return 7;
    snapshot(c);
    swri_resampler.free(&c);
    return ferror(stdout) ? 6 : 0;
}


int main(int argc, char **argv)
{
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    char line[256];
    if (argc != 2 || strcmp(argv[1], "batch"))
        return one(argc, argv);
    while (fgets(line, sizeof(line), stdin)) {
        char *args[12] = { argv[0] };
        char *word = strtok(line, " \n");
        int n = 1;
        int mode = atoi(word);
        while ((word = strtok(NULL, " \n")))
            args[n++] = word;
        fesetround(modes[mode]);
        feclearexcept(FE_ALL_EXCEPT);
        feraiseexcept(FE_DIVBYZERO);
        int status = one(n, args);
        if (status)
            return status;
        fprintf(stderr, "end %ld\n", ftell(stdout));
    }
    return ferror(stdin) ? 8 : 0;
}
