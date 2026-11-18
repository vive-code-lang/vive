/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/filters.h"
#include "libavutil/avconfig.h"
#include "libavutil/log.h"
#include "audio_quality.h"

/* The pinned af_asdr.c exposes its chosen format-specific callback through
 * the filter's private context. Calling it preserves the stock compilation
 * unit, including the actual compiler's vector body and scalar tail. */
typedef struct ChanStats {
    double u, v, uv;
} ChanStats;

typedef struct AudioSDRContext {
    int channels;
    uint64_t nb_samples;
    double max;
    ChanStats *chs;
    AVFrame *cache[2];
    int (*filter)(AVFilterContext *, void *, int, int);
} AudioSDRContext;

static uint64_t reported;
static unsigned reports;

static void read_report(void *ctx, int level, const char *format, va_list values)
{
    if (strstr(format, "ch%d: %g dB")) {
        (void)va_arg(values, int);
        double value = va_arg(values, double);
        memcpy(&reported, &value, sizeof(value));
        ++reports;
    }
}

static uint64_t next_word(uint64_t *state)
{
    *state ^= *state >> 12;
    *state ^= *state << 25;
    *state ^= *state >> 27;
    return *state * UINT64_C(2685821657736338717);
}

typedef union {
    float f[155];
    double d[155];
} Samples;

static void fill(Samples *plane, int n, int width, bool nonfinite, uint64_t *rng)
{
    for (int i = 0; i < n; ++i) {
        uint64_t bits = next_word(rng);
        if (width == 4) {
            uint32_t sample = bits & UINT32_MAX;
            sample = nonfinite ? UINT32_C(0x7f800001) | (sample & UINT32_C(0x804000ff))
                               : UINT32_C(0x3f000000) | (sample & UINT32_C(0x807fffff));
            memcpy(&plane->f[i], &sample, sizeof(sample));
        } else {
            bits = nonfinite ? UINT64_C(0x7ff0000000000001) | (bits & UINT64_C(0x80080000000000ff))
                             : UINT64_C(0x3fe0000000000000) | (bits & UINT64_C(0x800fffffffffffff));
            memcpy(&plane->d[i], &bits, sizeof(bits));
        }
    }
}

static int compare(const char *name, int mode, int width, int rounding, bool nonfinite)
{
    static const int lengths[] = {1, 3, 7, 8, 16, 17, 33, 34, 63, 65, 127, 155, 0, 2, 1};
    Samples data[2];
    uint8_t *planes[] = {(uint8_t *)&data[0], (uint8_t *)&data[1]};
    AVFrame frames[2] = {{.extended_data=&planes[0], .ch_layout.nb_channels=1},
                         {.extended_data=&planes[1], .ch_layout.nb_channels=1}};
    AVFilterLink in = {.ch_layout.nb_channels=1}, out = {.ch_layout.nb_channels=1};
    AVFilterLink *inputs[] = {&in};
    const AVFilter *filter = avfilter_get_by_name(name);
    AudioSDRContext s = {.cache={&frames[0], &frames[1]}};
    AVFilterContext ctx = {.filter=filter, .priv=&s, .inputs=inputs};
    /* FFmpeg stores these lanes in the aligned ChanStats array from av_calloc. */
    _Alignas(double) uint8_t stats[24] = {0};
    uint64_t rng = 19;
    if (!filter) {
        fprintf(stderr, "missing stock filter %s\n", name);
        return 1;
    }
    in.dst = &ctx;
    in.format = width == 4 ? AV_SAMPLE_FMT_FLTP : AV_SAMPLE_FMT_DBLP;
    out.src = &ctx;
    if (fesetround(rounding) || filter->outputs[0].config_props(&out) < 0) {
        fprintf(stderr, "%s/%d-byte: could not initialize stock filter\n", name, width);
        return 1;
    }

    for (size_t batch = 0; batch < sizeof(lengths)/sizeof(*lengths); batch++) {
        int n = frames[0].nb_samples = frames[1].nb_samples = lengths[batch];
        size_t bytes = (size_t)n * width;
        for (int input = 0; input < 2; ++input)
            fill(&data[input], n, width, nonfinite && batch > 0 && n <= 2, &rng);
        if (s.filter(&ctx, NULL, 0, 1)) {
            fprintf(stderr, "%s/%d-byte: stock slice failed\n", name, width);
            return 1;
        }
        if (!vive_quality_accumulate(planes[0], bytes, planes[1], bytes, stats, sizeof(stats),
                                     width, mode, AV_HAVE_BIGENDIAN) ||
            memcmp(stats, s.chs, sizeof(stats)) != 0) {
            fprintf(stderr, "%s/%d-byte, rounding %d, %d samples: channel statistics differ\n",name,width,rounding,n);
            return 1;
        }
        s.nb_samples += n;
    }

    uint64_t maximum, expected;
    memcpy(&maximum, &s.max, sizeof(maximum));
    if (!vive_quality_metric(stats, sizeof(stats), mode, maximum, s.nb_samples, AV_HAVE_BIGENDIAN, &expected))
        return 1;
    /* Our stack frames stay owned by this fixture. Stock uninit owns stats. */
    s.cache[0] = s.cache[1] = NULL;
    reports = 0;
    fffilter(filter)->uninit(&ctx);
    if (reports != 1 || reported != expected) {
        fprintf(stderr, "%s/%d-byte, rounding %d: report %016" PRIx64 " != %016" PRIx64 "\n",
                name,width,rounding,reported,expected);
        return 1;
    }
    return 0;
}

int main(void)
{
    static const char *names[] = {"asdr","asisdr","apsnr"};
    static const int rounds[] = {FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
    av_log_set_level(AV_LOG_INFO);
    av_log_set_callback(read_report);
    for (int mode = 0; mode < 3; mode++)
        for (int width = 4; width <= 8; width *= 2)
            for (int i = 0; i < 4; i++)
                for (int special = 0; special < 2; ++special)
                    if (compare(names[mode], mode, width, rounds[i], special))
                        return 1;
    puts("720 exact registered ChanStats comparisons and 48 exact binary64 reports");
    return 0;
}
