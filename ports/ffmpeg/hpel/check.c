/* Compare the installed HpelDSP table against every checked callback. */
#include "config.h"
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/attributes.h"
#include "libavutil/common.h"
#include "libavutil/cpu.h"
#include "libavcodec/avcodec.h"
#include "libavcodec/hpeldsp.h"

#include <hpel_adapter.h>

static uint32_t random_word(uint32_t *state)
{
    *state = *state * 1664525u + 1013904223u;
    return *state;
}

static op_pixels_func select_op(HpelDSPContext *c, int which, int size, int phase)
{
    switch (which) {
    case 0: return c->put_pixels_tab[size][phase];
    case 1: return c->avg_pixels_tab[size][phase];
    case 2: return c->put_no_rnd_pixels_tab[size][phase];
    default: return c->avg_no_rnd_pixels_tab[phase];
    }
}

int main(void)
{
    enum { pitch = 64, capacity = 64 * 31 };
    _Alignas(64) uint8_t source[capacity], first[capacity], second[capacity];
    uint32_t state = 3;
    unsigned total = 0;
    for (int cpu = 0; cpu < 2; cpu++) for (int exact = 0; exact < 2; exact++) {
        HpelDSPContext native = { 0 }, checked = { 0 };
        av_force_cpu_flags(cpu ? -1 : 0);
        ff_hpeldsp_init(&native, exact ? AV_CODEC_FLAG_BITEXACT : 0);
        vive_hpeldsp_portable(&checked, exact ? AV_CODEC_FLAG_BITEXACT : 0);
        for (int op = 0; op < 4; op++) {
            const int widths = op < 2 ? 4 : (op == 2 ? 2 : 1);
            for (int size = 0; size < widths; size++) for (int phase = 0; phase < 4; phase++) {
                op_pixels_func ref = select_op(&native, op, size, phase);
                op_pixels_func got = select_op(&checked, op, size, phase);
                for (int trial = 0; trial < 64; trial++) {
                    const int h = (size < 2 ? 4 : 2) * (1 + trial % 3);
                    const int stride = trial & 1 ? -pitch : pitch;
                    const int at = (stride < 0 ? h + 6 : 5) * pitch + 16;
                    for (unsigned i = 0; i < capacity; i++) {
                        const uint8_t v = random_word(&state) >> 24;
                        source[i] = trial < 8 ? (i + trial / 2) % 5 : v;
                        first[i] = second[i] = random_word(&state) >> 24;
                    }
                    const uint8_t *s = source + at + trial % 5;
                    /* Different columns in one plane have overlapping envelopes. */
                    int shared = trial >= 48;
                    ref(first + at, shared ? first + at + 32 : s, stride, h);
                    got(second + at, shared ? second + at + 32 : s, stride, h);
                    if (memcmp(first, second, capacity)) {
                        unsigned i = 0; while (first[i] == second[i]) i++;
                        fprintf(stderr, "cpu=%d exact=%d op=%d width=%d phase=%d stride=%d h=%d "
                                        "at=%u reference=%u checked=%u\n",
                                cpu, exact, op, 16 >> size, phase, stride, h, i,
                                first[i], second[i]);
                        return 1;
                    }
                    total++;
                }
            }
        }
    }
    /* A short second row must blend its first group exactly once. */
    memset(source, 10, 32);
    memset(first, 2, 32);
    memset(second, 6, 24);
    memset(second + 24, 2, 8);
    if (vive_hpel_predict(source, 31, first, 32, 0, 0, 16, 16, 2, 0, 0, 1, 1) ||
        memcmp(first, second, 32)) {
        fprintf(stderr, "short source row changed the blended prefix\n");
        return 1;
    }
    printf("%u complete destination buffers matched across all 44 HpelDSP callbacks\n", total);
    return 0;
}
