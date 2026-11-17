/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Time the installed H.264 callbacks and retain their active destination rows. */
#define _POSIX_C_SOURCE 200809L
#include "libavcodec/h264qpel.h"
#include "libavutil/avassert.h"
#include "libavutil/common.h"
#include "libavutil/cpu.h"
#if CHECKED
#include "h264_mc_luma_adapter.h"
#endif
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static uint64_t nanoseconds(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t))
        abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static uint32_t random_word(uint32_t *state)
{
    uint32_t v = *state;
    v ^= v << 13;
    v ^= v >> 17;
    v ^= v << 5;
    return *state = v;
}

static void fill(uint8_t *buf, size_t count, unsigned depth, uint32_t seed)
{
    const unsigned unit = 1 + (depth > 8), mask = (1u << depth) - 1;
    for (size_t i = 0; i < count; i += unit) {
        unsigned v = random_word(&seed) & mask;
        if (unit == 2) {
            uint16_t sample = v;
            memcpy(buf + i, &sample, sizeof(sample));
        } else {
            buf[i] = v;
        }
    }
}

int main(int argc, char **argv)
{
    if (argc != 4)
        return 2;
    const int calls = atoi(argv[1]), depth = atoi(argv[2]), unit = 1 + (depth > 8);
    FILE *rows = fopen(argv[3], "wb");
    if (!rows || calls < 1)
        return 2;

    H264QpelContext table;
#if CHECKED
    vive_qpel_init(&table, depth);
#else
    ff_h264qpel_init(&table, depth);
#endif
    enum { pitch = 128, height = 96 };
    const int origins[] = { 32*pitch + 16*unit, 34*pitch + 32*unit,
                            36*pitch + 16*unit, 38*pitch + 32*unit };
    uint8_t *src = aligned_alloc(64, pitch * height);
    uint8_t *dst = aligned_alloc(64, pitch * height);
    if (!src || !dst)
        return 2;
    fill(src, pitch * height, depth, 264);

    for (int index = 0; index < 3; index++) {
        const int side = 16 >> index;
        for (int phase = 0; phase < 16; phase++) {
            const qpel_mc_func ops[] = { table.put_h264_qpel_pixels_tab[index][phase],
                                         table.avg_h264_qpel_pixels_tab[index][phase] };
            for (int sign = 1; sign >= -1; sign -= 2) {
                const int stride = sign * pitch;
                fill(dst, pitch * height, depth, 291 + index + phase + sign);
                const uint64_t start = nanoseconds();
                for (int k = 0; k < calls; k++) {
                    const int pos = origins[(k >> 1) & 3];
                    ops[k & 1](dst + pos, src + pos, stride);
                }
                const uint64_t elapsed = nanoseconds() - start;
                for (int i = 0; i < 4; i++) {
                    for (int y = 0; y < side; y++) {
                        const size_t bytes = side * unit;
                        if (fwrite(dst + origins[i] + y*stride, 1, bytes, rows) != bytes)
                            abort();
                    }
                }
                printf("%d %d %d %d %d %" PRIu64 "\n", depth, side, phase, sign, calls, elapsed);
            }
        }
    }
    if (fclose(rows))
        abort();
    free(dst);
    free(src);
    return 0;
}
