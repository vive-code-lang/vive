/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stddef.h>

static uint64_t order_calls, window_calls, avx2_calls, correlation_calls;

bool __real_vive_flac_profile_order(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool __wrap_vive_flac_profile_order(const uint8_t *p, size_t n, uint64_t a, uint64_t b, uint64_t c, uint64_t *out)
{
    ++order_calls;
    return __real_vive_flac_profile_order(p, n, a, b, c, out);
}

#if OBSERVE_LPC
#define COUNT_LPC(name, counter) \
    bool __real_vive_flac_lpc_##name(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *); \
    bool __wrap_vive_flac_lpc_##name(const uint8_t *p, size_t n, uint8_t *q, size_t m, uint64_t a, uint64_t b, uint64_t c, uint64_t *out) \
    { \
        ++counter; \
        return __real_vive_flac_lpc_##name(p, n, q, m, a, b, c, out); \
    }
COUNT_LPC(window, window_calls)
COUNT_LPC(autocorr, correlation_calls)
#if OBSERVE_AVX2
COUNT_LPC(window_avx2, avx2_calls)
#endif
#endif

__attribute__((destructor)) static void report(void)
{
    fprintf(stderr, "flac-providers %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
            order_calls, window_calls, avx2_calls, correlation_calls);
}
