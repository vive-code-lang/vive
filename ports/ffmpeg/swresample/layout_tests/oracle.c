/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
 * Compare Surface to the configured FFmpeg object's selected channel filter.
 * The template's static names are needed by the same dispatch query as the port.
 */
#include <fenv.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#define swri_resample_dsp_init layout_test_dsp_init
#include "libswresample/resample_dsp.c"
#include "stock_dispatch.h"
#include "available_cpu.h"
#include "vive_swr.h"

bool vive_swr_vector_dot(const uint8_t *, size_t, const uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *);

static uint32_t state = 1;
static uint64_t sample(int width)
{
    state = state * UINT32_C(1664525) + UINT32_C(1013904223);
    uint64_t sign = state >> 31;
    if (width == 4)
        return (sign << 31) | ((uint64_t)(110 + state % 32) << 23) |
               (state & UINT32_C(0x7fffff));
    uint64_t high = state & UINT32_C(0xfffff);
    state = state * UINT32_C(1664525) + UINT32_C(1013904223);
    return (sign << 63) | ((uint64_t)(1005 + state % 32) << 52) | (high << 32) | state;
}

static void store(uint8_t *address, int width, uint64_t value)
{
    if (width == 4) {
        uint32_t bits = value;
        memcpy(address, &bits, sizeof(bits));
    } else {
        memcpy(address, &value, sizeof(value));
    }
}

static void fill(uint8_t *p, size_t length, int width, int exceptional)
{
    for (size_t i = 0; i < length; i += width) {
        uint64_t value = sample(width);
        if (exceptional) {
            uint64_t inf = width == 4 ? UINT32_C(0x7f800000) : UINT64_C(0x7ff0000000000000);
            uint64_t quiet = width == 4 ? UINT32_C(0x400000) : UINT64_C(0x8000000000000);
            uint64_t sign = width == 4 ? UINT32_C(0x80000000) : UINT64_C(0x8000000000000000);
            switch ((state >> 14) % 23) {
            case 0: value = inf | quiet | (state & 255); break;
            case 1: value = inf | (state & 255) | 1; break;
            case 2: value = sign; break;
            case 3: value = (state & 255) + 1; break;
            case 4: value = inf | (value & sign); break;
            }
        }
        store(p + i, width, value);
    }
}

static int compare(ResampleContext *c, int width, int linear, int layout,
                   int corpus, int *checks)
{
    for (int taps = 1; taps <= 68; taps += taps == 1 ? 1 : 2) {
        _Alignas(32) uint8_t bank[4 * 72 * 8], source[80 * 8];
        c->filter_bank = bank;
        c->filter_length = taps;
        c->filter_alloc = (taps + 7) & ~7;
        c->src_incr = corpus == 2 ? 1048576 : 1000003;
        if (corpus == 2) {
            /* The selected horizontal sum cancels exactly. Another packed
             * lane adds two maximum finite samples and can overflow. */
            const uint64_t one = width == 4 ? UINT32_C(0x3f800000) : UINT64_C(0x3ff0000000000000);
            const uint64_t max = width == 4 ? UINT32_C(0x7f7fffff) : UINT64_C(0x7fefffffffffffff);
            const uint64_t sign = width == 4 ? UINT32_C(0x80000000) : UINT64_C(0x8000000000000000);
            memset(bank, 0, sizeof(bank));
            for (int i = 0; i < 4; i++) {
                uint8_t *row = bank + i * c->filter_alloc * width;
                store(row, width, max | sign);
                store(row + 8, width, max);
            }
            for (size_t off = 0; off < sizeof(source); off += width)
                store(source + off, width, one);
        } else {
            fill(bank, sizeof(bank), width, corpus);
            fill(source, sizeof(source), width, corpus);
        }
        for (int phase = 0; phase < 3; phase++)
            for (int j = 0; j < 5; j++) {
                uint64_t out = 0, expected = 0, actual = 0;
                c->index = phase;
                c->frac = j == 4 ? c->src_incr - 1 : j * 212401;
                feclearexcept(FE_ALL_EXCEPT);
                (linear ? c->dsp.resample_linear : c->dsp.resample_common)(
                    c, &out, source + width, 1, 0);
                int expected_flags = fetestexcept(FE_ALL_EXCEPT);
                feclearexcept(FE_ALL_EXCEPT);
                if (width == 4) {
                    uint32_t bits;
                    memcpy(&bits, &out, sizeof(bits));
                    expected = bits;
                } else {
                    expected = out;
                }
                bool ok = vive_swr_vector_dot(source, sizeof(source), bank, sizeof(bank),
                        width, phase * c->filter_alloc * width, taps, c->filter_alloc,
                        width, HAVE_BIGENDIAN, layout, linear, c->frac, c->src_incr,
                        &actual);
                int flags = fetestexcept(FE_ALL_EXCEPT);
                if (!ok || actual != expected || flags != expected_flags) {
                    fprintf(stderr, "layout=%d width=%d linear=%d taps=%d phase=%d frac=%d round=%d corpus=%d stock=%llx/%x vive=%llx/%x\n",
                        layout,width,linear,taps,phase,c->frac,
                        fegetround(), corpus,
                        (unsigned long long)expected, expected_flags,
                        (unsigned long long)actual, flags);
                    return 1;
                }
                (*checks)++;
            }
    }
    return 0;
}

int main(void)
{
    int masks[] = {
        -1,
#if ARCH_X86
        AV_CPU_FLAG_SSE | AV_CPU_FLAG_SSE2,
        AV_CPU_FLAG_SSE | AV_CPU_FLAG_SSE2 | AV_CPU_FLAG_AVX,
        AV_CPU_FLAG_SSE | AV_CPU_FLAG_SSE2 | AV_CPU_FLAG_AVX | AV_CPU_FLAG_FMA3,
#endif
    };
    int flags = av_get_cpu_flags(), checks[7] = {0};
    for (unsigned k = 0; k < sizeof(masks)/sizeof(masks[0]); k++) {
        av_force_cpu_flags(flags & masks[k]);
        for (int width = 4; width <= 8; width += 4) {
            ResampleContext c = { .format = width == 4 ? AV_SAMPLE_FMT_FLTP : AV_SAMPLE_FMT_DBLP,
                                  .phase_count = 3, .src_incr = 1000003 };
            layout_test_dsp_init(&c);
            for (int linear = 0; linear <= 1; linear++) {
                int layout = swri_vive_float_layout(&c, linear);
                uint64_t common_order, linear_order;
                if (!vive_swr_fir_layout(c.format, swr_cpu_capabilities(), &common_order, &linear_order) ||
                    (uint64_t)layout != (linear ? linear_order : common_order)) {
                    fprintf(stderr, "Surface CPU selection differs from stock on %d/%d\n", c.format, linear);
                    return 1;
                }
                if (!layout)
                    continue;
                int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
                for (unsigned m = 0; m < sizeof(modes)/sizeof(modes[0]); m++) {
                    if (fesetround(modes[m]))
                        return 1;
                    for (int corpus = 0; corpus < 3; corpus++)
                        if (compare(&c, width, linear, layout, corpus, checks + layout))
                            return 1;
                }
            }
        }
    }
    int total = 0;
    for (int i = 0; i < 7; i++)
        if (checks[i]) {
            printf("layout %d: %d exact output words\n", i, checks[i]);
            total += checks[i];
        }
    return total == 0 ? 77 : 0;
}
