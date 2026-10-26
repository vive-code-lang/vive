/* Exercise the public libswresample API with fragmented input, tiny output
 * buffers, a finite rate compensation window, flush and upstream OOM. */
#include <assert.h>
#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/channel_layout.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include "libswresample/swresample.h"

static SwrContext *context(int planar, int point)
{
    SwrContext *s = NULL;
    AVChannelLayout stereo = AV_CHANNEL_LAYOUT_STEREO;
    assert(swr_alloc_set_opts2(&s, &stereo, planar ? AV_SAMPLE_FMT_S16P : AV_SAMPLE_FMT_S16,
        point ? 48000 : 44100, &stereo, planar ? AV_SAMPLE_FMT_S16 : AV_SAMPLE_FMT_S16P, point ? 44100 : 48000, 0, NULL) == 0);
    assert(av_opt_set(s, "internal_sample_fmt", "s16p", 0) == 0);
    assert(av_opt_set_int(s, "phase_shift", point ? 0 : 3, 0) == 0);
    if (point) assert(av_opt_set_int(s, "filter_size", 0, 0) == 0);
    assert(swr_init(s) == 0);
    return s;
}

static void no_memory(int point)
{
    SwrContext *s = context(1, point);
    int16_t input[8192] = {0}, left[4096], right[4096];
    const uint8_t *in[] = {(const uint8_t *)input};
    uint8_t *out[] = {(uint8_t *)left, (uint8_t *)right};
    memset(left, 0xa5, sizeof left); memset(right, 0xa5, sizeof right);
    av_max_alloc(128);
    int ret = swr_convert(s, out, 4096, in, 4096);
    av_max_alloc(INT_MAX);
    assert(ret == AVERROR(ENOMEM));
    for (size_t i = 0; i < 4096; i++) assert((uint16_t)left[i] == 0xa5a5 && (uint16_t)right[i] == 0xa5a5);
    assert(swr_convert(s, out, 4096, in, 4096) > 0);
    swr_free(&s);
}

static void emit(FILE *f, const int16_t *left, const int16_t *right, int n, int planar)
{
    for (int i = 0; i < n; i++) {
        uint16_t a = left[planar ? i : 2*i], b = planar ? right[i] : left[2*i+1];
        fputc(a & 255, f); fputc(a >> 8, f); fputc(b & 255, f); fputc(b >> 8, f);
    }
}

/* The logical cursor can skip more samples than the last one actually read.
 * Exercise stock's public domain-error trajectory through the following block. */
static int overshoot(int rate, int phase_shift)
{
    AVChannelLayout mono = AV_CHANNEL_LAYOUT_MONO;
    SwrContext *s = NULL;
    assert(swr_alloc_set_opts2(&s, &mono, AV_SAMPLE_FMT_S16, rate, &mono,
                              AV_SAMPLE_FMT_S16, 48000, 0, NULL) == 0);
    assert(av_opt_set(s, "internal_sample_fmt", "s16p", 0) == 0);
    assert(av_opt_set_int(s, "filter_size", 0, 0) == 0);
    assert(av_opt_set_int(s, "phase_shift", phase_shift, 0) == 0);
    assert(av_opt_set_int(s, "exact_rational", 0, 0) == 0);
    assert(swr_init(s) == 0);
    int16_t input[4096], output[4096];
    for (int i=0;i<4096;i++) input[i]=(i*379)&32767;
    const uint8_t *in[] = {(const uint8_t *)input};
    uint8_t *out[] = {(uint8_t *)output};
    const int sizes[] = {4096,4096,4096,83,0};
    for (size_t i=0;i<sizeof sizes / sizeof *sizes;i++) {
        int n=swr_convert(s,out,4096,sizes[i] ? in : NULL,sizes[i]);
        printf("%d %d %lld %lld\n",sizes[i],n,(long long)swr_get_delay(s,48000),
               (long long)swr_next_pts(s,INT64_MIN));
    }
    swr_free(&s);
    return 0;
}

int main(int argc, char **argv)
{
    assert(argc == 4);
    if (!strcmp(argv[1], "overshoot")) return overshoot(atoi(argv[2]), atoi(argv[3]));
    int planar = atoi(argv[1]), point = atoi(argv[2]);
    no_memory(point);
    SwrContext *s = context(planar, point);
    FILE *f = fopen(argv[3], "wb"); assert(f);
    const int chunks[] = {1, 3, 19, 2, 97, 137, 71}, caps[] = {0, 1, 11, 91, 23, 128};
    int16_t a[512], b[512], left[256], right[256];
    const uint8_t *in[] = {(uint8_t *)a, (uint8_t *)b};
    uint8_t *out[] = {(uint8_t *)left, (uint8_t *)right};
    int input = 0, output = 0, n, k = 0;
    while (input < 8193) {
        int take = chunks[k % 7], cap = caps[k % 6];
        if (take > 8193-input) take = 8193-input;
        for (int i = 0; i < take; i++) {
            int x = ((input+i)*3271 & 65535) - 32768;
            int y = (((input+i)*1377 + 8191) & 65535) - 32768;
            if (planar) { a[2*i] = x; a[2*i+1] = y; } else { a[i] = x; b[i] = y; }
        }
        if (k == 48) assert(swr_set_compensation(s, 7, 109) == 0);
        n = swr_convert(s, out, cap, in, take);
        assert(n >= 0 && n <= cap);
        input += take; output += n; ++k;
        assert(swr_next_pts(s, INT64_MIN) == output * (int64_t)(point ? 44100 : 48000));
        emit(f, left, right, n, planar);
        printf("%d %d %d %d %lld %lld\n", take, cap, n, output,
               (long long)swr_get_delay(s, 7056000), (long long)swr_next_pts(s, INT64_MIN));
    }
    do {
        n = swr_convert(s, out, 67, NULL, 0);
        assert(n >= 0 && n <= 67); output += n;
        assert(swr_next_pts(s, INT64_MIN) == output * (int64_t)(point ? 44100 : 48000));
        emit(f, left, right, n, planar);
        printf("0 67 %d %d %lld %lld\n", n, output,
               (long long)swr_get_delay(s, 7056000), (long long)swr_next_pts(s, INT64_MIN));
    } while (n);
    assert(!fclose(f));
    swr_free(&s);
}
