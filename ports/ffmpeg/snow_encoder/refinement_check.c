/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "refinement_api.h"
#include <stdio.h>
#include <string.h>

typedef struct Node {
    uint64_t mv, attr;
} Node;

static Node blocks[4];
static uint32_t cache[1024];
static int evaluations;

bool vsrf_node(uint64_t job, uint64_t at, uint64_t *mv, uint64_t *attr)
{
    *mv = blocks[at].mv;
    *attr = blocks[at].attr;
    return true;
}

bool vsrf_store_node(uint64_t job, uint64_t at, uint64_t mv, uint64_t attr)
{
    blocks[at] = (Node){ mv, attr };
    return true;
}

bool vsrf_generation(uint64_t job, uint64_t *value)
{
    *value = 0x400000;
    return true;
}

bool vsrf_cache_entry(uint64_t job, uint64_t slot, uint64_t *value)
{
    *value = cache[slot];
    return true;
}

bool vsrf_cache_write(uint64_t job, uint64_t slot, uint64_t value)
{
    cache[slot] = value;
    return true;
}

bool vsrf_score(uint64_t job, uint64_t bx, uint64_t by, uint64_t quad, uint64_t *score)
{
    if (quad)
        for (unsigned i = 1; i < 4; i++)
            if (memcmp(&blocks[0], &blocks[i], sizeof(Node))) return false;
    *score = 12;
    evaluations++;
    return true;
}

static int candidates(void)
{
    const Node initial[] = {{0, 0x203123456}, {3, 0}, {7, 0}, {12, 0}};
    uint64_t score;
    memcpy(blocks, initial, sizeof(blocks));
    /* A rejected quad restores four independent nodes. Its cache hit must
     * still skip scoring when the caller later offers a higher budget. */
    if (!vive_snow_refine_trial(0, 0, 0, 2, 7, -3, 1, 10, 2, 0, &score) ||
        score != 10 || evaluations != 1 || memcmp(blocks, initial, sizeof(blocks))) return 1;
    if (!vive_snow_refine_trial(0, 0, 0, 2, 7, -3, 1, 50, 2, 0, &score) ||
        score != 50 || evaluations != 1 || memcmp(blocks, initial, sizeof(blocks))) return 1;
    if (!vive_snow_refine_trial(0, 0, 0, 2, -9, 4, 1, 50, 2, 0, &score) ||
        score != 12 || evaluations != 2) return 1;
    for (unsigned i = 0; i < 4; i++)
        if (blocks[i].mv != UINT64_C(0x10004fff7) || blocks[i].attr != UINT64_C(0x202123456)) return 1;
    Node best = blocks[0];
    if (!vive_snow_refine_trial(0, 0, 0, 1, 0x102030, 0, 0, 13, 2, 1, &score) ||
        score != 13 || evaluations != 3 || memcmp(&best, &blocks[0], sizeof(best))) return 1;
    if (!vive_snow_refine_trial(0, 0, 0, 1, 0x102030, 0, 0, 14, 2, 1, &score) ||
        score != 13 || evaluations != 4 || blocks[0].attr != UINT64_C(0x203102030)) return 1;
    return 0;
}

static int mask_edges(void)
{
    uint8_t weights[1024], edges[32][32];
    for (unsigned i = 0; i < sizeof(weights); i++)
        weights[i] = (i * 73 ^ i / 11) & 255;
    for (int bw = 8; bw <= 16; bw *= 2) {
        int side = 2*bw;
        for (unsigned mask = 0; mask < 16; mask++) {
            if (!vive_snow_refine_edges(weights, side*side, &edges[0][0], sizeof(edges), bw,
                                        mask&1, mask&2, mask&4, mask&8)) return 1;
            for (int y = 0; y < side; y++) {
                for (int x = 0; x < side; x++) {
                    int left = (x < bw ? mask&1 : mask&4) != 0;
                    int top = (y < bw ? mask&2 : mask&8) != 0;
                    int x0 = left ? x/bw*bw : x;
                    int y0 = top ? y/bw*bw : y;
                    unsigned sum = weights[y0*side+x0];
                    if (left) sum += weights[y0*side+x0+bw-1];
                    if (top) sum += weights[(y0+bw-1)*side+x0];
                    if (left && top) sum += weights[(y0+bw-1)*side+x0+bw-1];
                    if (edges[y][x] != (uint8_t)sum) return 1;
                }
            }
        }
    }
    return 0;
}

int main(void)
{
    if (mask_edges() || candidates()) return 1;
    puts("Snow refinement: 32 edge masks, quad rollback, cache hit, vector merge, and penalized intra selection matched");
    return 0;
}
