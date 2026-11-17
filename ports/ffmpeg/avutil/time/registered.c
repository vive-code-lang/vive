/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include "libavutil/common.h"
#include "libavutil/mathematics.h"

static void observe(int64_t word)
{
    fwrite(&word, sizeof(word), 1, stdout);
}

static void clock_history(int64_t ts, AVRational in, AVRational samples, AVRational out)
{
    int64_t last = INT64_MIN;
    const int64_t epochs[] = {ts, ts, (int64_t)((uint64_t)ts + 1), ts, 0};
    for (unsigned k = 0; k < FF_ARRAY_ELEMS(epochs); k++) {
        if (epochs[k] != INT64_MIN) {
            observe(av_rescale_delta(in, epochs[k], samples, k + 1, &last, out));
            observe(last);
        }
    }
}

int main(void)
{
    const int64_t times[] = {INT64_MIN, INT64_MIN + 1, INT64_MIN / 2 - 1, INT64_MIN / 2,
                             -1000001, -7, -1, 0, 1, 7, 1000001, INT64_MAX / 2,
                             INT64_MAX / 2 + 1, INT64_MAX - 1, INT64_MAX};
    const AVRational clocks[] = {{1, 1}, {1, 1000}, {1, 90000}, {1001, 30000},
                                 {1, 48000}, {INT_MAX, 1}, {1, INT_MAX}, {46341, 2147395600}};
    const uint64_t moduli[] = {1, 2, 4, 256, UINT64_C(1) << 32, UINT64_C(1) << 63};
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(times); i++) {
        int64_t ts = times[i];
        for (unsigned j = 0; j < FF_ARRAY_ELEMS(times); j++) {
            observe(av_gcd(ts, times[j]));
            for (unsigned k = 0; k < FF_ARRAY_ELEMS(moduli); k++)
                observe(av_compare_mod(ts, times[j], moduli[k]));
        }
        for (unsigned a = 0; a < FF_ARRAY_ELEMS(clocks); a++) {
            for (unsigned b = 0; b < FF_ARRAY_ELEMS(clocks); b++) {
                observe(av_rescale_q(ts, clocks[a], clocks[b]));
                observe(av_add_stable(clocks[a], ts, clocks[b], 1));
                observe(av_add_stable(clocks[a], ts, clocks[b], -1));
                for (unsigned c = 0; ts != INT64_MIN && c < FF_ARRAY_ELEMS(clocks); c++)
                    clock_history(ts, clocks[a], clocks[b], clocks[c]);
            }
        }
    }
    return ferror(stdout) != 0;
}
