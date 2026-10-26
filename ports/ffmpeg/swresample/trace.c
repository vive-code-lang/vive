/* Test-only link interposer. A selected call receives a short actual output
 * view, so failure exercises the checked implementation and registered error path. */
#include "vive_swr.h"
#include <stdio.h>
#include <stdlib.h>

#define FIR_ARGS const uint8_t *src, size_t ns, const uint8_t *bank, size_t nb, \
    uint8_t *dst, size_t nd, uint64_t n, uint64_t taps, uint64_t stride, \
    uint64_t phases, uint64_t phase, uint64_t frac, uint64_t den, uint64_t step, \
    uint64_t rem, uint64_t linear, uint64_t big, uint64_t *used, uint64_t *next, uint64_t *tail

bool observed_fir_s16(FIR_ARGS);

bool vive_swr_fir_s16(FIR_ARGS)
{
    static unsigned long calls;
    const char *log = getenv("VIVE_SWR_TRACE"), *fail = getenv("VIVE_SWR_SHORT_CALL");
    unsigned long ordinal = ++calls;
    if (fail && ordinal == strtoul(fail, NULL, 10) && nd)
        --nd;
    bool ok = observed_fir_s16(src, ns, bank, nb, dst, nd, n, taps, stride,
                               phases, phase, frac, den, step, rem, linear, big, used, next, tail);
    if (log) {
        FILE *stream = fopen(log, "a");
        if (!stream) abort();
        fprintf(stream, "%lu %zu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %d %llu %llu %llu\n",
                ordinal, ns / 2, (unsigned long long)n, (unsigned long long)taps,
                (unsigned long long)phases, (unsigned long long)phase, (unsigned long long)frac,
                (unsigned long long)den, (unsigned long long)step, (unsigned long long)rem,
                (unsigned long long)linear, (unsigned long long)big, ok,
                (unsigned long long)(ok ? *used : 0), (unsigned long long)(ok ? *next : 0),
                (unsigned long long)(ok ? *tail : 0));
        if (fclose(stream)) abort();
    }
    return ok;
}
