/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _POSIX_C_SOURCE 200809L
#include "libavcodec/vp56dsp.h"
#include "libavutil/cpu.h"
#include "libavutil/intreadwrite.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct {
    uint8_t *source, *output, *first, *dest;
    uint8_t expected[64];
    int16_t horizontal[4], vertical[4];
    int stride, pitch;
} Block;

static int read_block(FILE *file, Block *block)
{
    uint8_t header[20], row[11];
    if (fread(header, 1, sizeof(header), file) != sizeof(header))
        return -1;
    block->stride = (int32_t)AV_RL32(header);
    block->pitch = abs(block->stride);
    if (block->pitch < 11)
        return -1;
    for (int x = 0; x < 4; x++) {
        block->horizontal[x] = (int16_t)AV_RL16(header + 4 + 2*x);
        block->vertical[x] = (int16_t)AV_RL16(header + 12 + 2*x);
    }
    block->source = calloc(11, block->pitch);
    block->output = malloc(8 * block->pitch);
    if (!block->source || !block->output)
        return -1;
    memset(block->output, 0xcd, 8 * block->pitch);
    block->first = block->source + (block->stride > 0 ? 1 : 9) * block->pitch + 1;
    block->dest = block->output + (block->stride > 0 ? 0 : 7) * block->pitch;
    for (int y = 0; y < 11; y++) {
        if (fread(row, 1, sizeof(row), file) != sizeof(row))
            return -1;
        memcpy(block->first + (y - 1) * block->stride - 1, row, sizeof(row));
    }
    return fread(block->expected, 1, 64, file) == 64 ? 0 : -1;
}

static int compare(const Block *block, int emit)
{
    for (int y = 0; y < 8; y++) {
        const uint8_t *row = block->dest + y * block->stride;
        if (memcmp(row, block->expected + 8*y, 8))
            return -1;
        for (int x = 8; x < block->pitch; x++)
            if (row[x] != 0xcd)
                return -1;
        if (emit && fwrite(row, 1, 8, stdout) != 8)
            return -1;
    }
    return 0;
}

static uint64_t now(clockid_t clock)
{
    struct timespec t;
    clock_gettime(clock, &t);
    return (uint64_t)t.tv_sec * 1000000000ULL + t.tv_nsec;
}

__attribute__((noinline))
static uint64_t run_blocks(VP6DSPContext *dsp, Block *blocks, int count, int repeats)
{
    uint64_t sum = 0;
    for (int repeat = 0; repeat < repeats; repeat++)
        for (int i = 0; i < count; i++) {
            Block *b = blocks + i;
            dsp->vp6_filter_diag4(b->dest, b->first, b->stride, b->horizontal, b->vertical);
            sum += b->dest[(i + repeat) & 7];
        }
    return sum;
}

int main(int argc, char **argv)
{
    uint8_t header[8];
    if (argc != 5)
        return 2;
    if (!strcmp(argv[1], "scalar"))
        av_force_cpu_flags(0);
    else if (strcmp(argv[1], "default"))
        return 2;
    FILE *file = fopen(argv[2], "rb");
    if (!file || fread(header, 1, 8, file) != 8 || memcmp(header, "V6D1", 4))
        return 3;
    int count = (int)AV_RL32(header + 4);
    Block *blocks = calloc(count, sizeof(*blocks));
    if (!blocks || count <= 0)
        return 3;
    for (int i = 0; i < count; i++)
        if (read_block(file, blocks + i))
            return 3;
    if (fgetc(file) != EOF)
        return 3;
    fclose(file);
    VP6DSPContext dsp;
    ff_vp6dsp_init(&dsp);
    for (int i = 0; i < count; i++) {
        Block *b = blocks + i;
        dsp.vp6_filter_diag4(b->dest, b->first, b->stride, b->horizontal, b->vertical);
        if (compare(b, !strcmp(argv[3], "check")))
            return 4;
    }
    if (!strcmp(argv[3], "bench")) {
        int repeats = atoi(argv[4]);
        if (repeats < 1)
            return 2;
        uint64_t wall = now(CLOCK_MONOTONIC), cpu = now(CLOCK_THREAD_CPUTIME_ID);
        uint64_t checksum = run_blocks(&dsp, blocks, count, repeats);
        cpu = now(CLOCK_THREAD_CPUTIME_ID) - cpu;
        wall = now(CLOCK_MONOTONIC) - wall;
        for (int i = 0; i < count; i++)
            if (compare(blocks + i, 0))
                return 4;
        printf("%d %d %llu %llu %llu\n", count, repeats,
               (unsigned long long)wall, (unsigned long long)cpu,
               (unsigned long long)checksum);
    } else if (strcmp(argv[3], "check")) {
        return 2;
    }
    for (int i = 0; i < count; i++) {
        free(blocks[i].source);
        free(blocks[i].output);
    }
    free(blocks);
    return 0;
}
