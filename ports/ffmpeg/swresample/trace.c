/* Test-only link interposer. Shorten a real view to exercise checked refusal. */
#include "vive_swr.h"
#include <stdio.h>
#include <stdlib.h>

#define FIR_ARGS const uint8_t *src, size_t ns, const uint8_t *bank, size_t nb, \
    uint8_t *dst, size_t nd, uint64_t n, uint64_t taps, uint64_t stride, \
    uint64_t phases, uint64_t phase, uint64_t frac, uint64_t den, uint64_t step, \
    uint64_t rem, uint64_t linear, uint64_t big
#define OUTPUTS uint64_t *used, uint64_t *next, uint64_t *tail
#define POINT_ARGS const uint8_t *src, size_t ns, uint8_t *dst, size_t nd, uint64_t frames, \
    uint64_t limit, uint64_t width, uint64_t index, uint64_t frac, uint64_t den, uint64_t increment
#define POINT_OUT uint64_t *count, uint64_t *used, uint64_t *next, uint64_t *tail

bool observed_swr_fir_integer(FIR_ARGS, uint64_t, uint64_t, OUTPUTS);
bool observed_swr_fir_float(FIR_ARGS, uint64_t, uint64_t, uint64_t, OUTPUTS);
bool observed_swr_fir_s16(FIR_ARGS, OUTPUTS);
bool observed_swr_point(POINT_ARGS, POINT_OUT);

static size_t shorten(size_t size, const char *key, unsigned long ordinal)
{
    const char *fail = getenv(key);
    return size && fail && ordinal == strtoul(fail, NULL, 10) ? size - 1 : size;
}

static FILE *open_trace(const char *key)
{
    const char *path = getenv(key);
    if (!path) return NULL;
    FILE *stream = fopen(path, "a");
    if (!stream) abort();
    return stream;
}

bool vive_swr_fir_s16(FIR_ARGS, OUTPUTS)
{
    return observed_swr_fir_s16(src, ns, bank, nb, dst, nd, n, taps, stride, phases, phase,
                                frac, den, step, rem, linear, big, used, next, tail);
}

static void record_fir(unsigned long ordinal, uint64_t frames, uint64_t n, uint64_t taps, uint64_t phases,
                       uint64_t phase, uint64_t frac, uint64_t den, uint64_t step, uint64_t rem,
                       uint64_t linear, uint64_t big, bool ok, OUTPUTS)
{
    FILE *stream = open_trace("VIVE_SWR_TRACE");
    if (stream) {
        fprintf(stream, "%lu %zu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %d %llu %llu %llu\n",
                ordinal, (size_t)frames, (unsigned long long)n, (unsigned long long)taps,
                (unsigned long long)phases, (unsigned long long)phase, (unsigned long long)frac,
                (unsigned long long)den, (unsigned long long)step, (unsigned long long)rem,
                (unsigned long long)linear, (unsigned long long)big, ok,
                (unsigned long long)(ok ? *used : 0), (unsigned long long)(ok ? *next : 0),
                (unsigned long long)(ok ? *tail : 0));
        if (fclose(stream)) abort();
    }
}

bool vive_swr_fir_integer(FIR_ARGS, uint64_t unit, uint64_t logical, OUTPUTS)
{
    static unsigned long calls;
    unsigned long ordinal = ++calls;
    nd = shorten(nd, "VIVE_SWR_SHORT_CALL", ordinal);
    bool ok = observed_swr_fir_integer(src, ns, bank, nb, dst, nd, n, taps, stride,
        phases, phase, frac, den, step, rem, linear, big, unit, logical, used, next, tail);
    record_fir(ordinal, ns / unit, n, taps, phases, phase, frac, den, step, rem, linear, big,
               ok, used, next, tail);
    return ok;
}

bool vive_swr_fir_float(FIR_ARGS, uint64_t unit, uint64_t logical, uint64_t layout, OUTPUTS)
{
    static unsigned long calls;
    unsigned long ordinal = ++calls;
    nd = shorten(nd, "VIVE_SWR_SHORT_CALL", ordinal);
    bool ok = observed_swr_fir_float(src, ns, bank, nb, dst, nd, n, taps, stride,
        phases, phase, frac, den, step, rem, linear, big, unit, logical, layout, used, next, tail);
    record_fir(ordinal, ns / unit, n, taps, phases, phase, frac, den, step, rem, linear, big,
               ok, used, next, tail);
    return ok;
}

bool vive_swr_point(POINT_ARGS, POINT_OUT)
{
    static unsigned long calls;
    unsigned long ordinal = ++calls;
    nd = shorten(nd, "VIVE_SWR_SHORT_POINT", ordinal);
    bool ok = observed_swr_point(src, ns, dst, nd, frames, limit, width, index, frac,
                                den, increment, count, used, next, tail);
    FILE *stream = open_trace("VIVE_SWR_POINT_TRACE");
    if (stream) {
        fprintf(stream,"%lu %llu %llu %llu %llu %llu %llu %llu %d %llu %llu %llu %llu\n", ordinal,
                (unsigned long long)frames, (unsigned long long)limit, (unsigned long long)width,
                (unsigned long long)index, (unsigned long long)frac, (unsigned long long)den,
                (unsigned long long)increment, ok, (unsigned long long)(ok ? *count : 0),
                (unsigned long long)(ok ? *used : 0), (unsigned long long)(ok ? *next : 0),
                (unsigned long long)(ok ? *tail : 0));
        if (fclose(stream)) abort();
    }
    return ok;
}
