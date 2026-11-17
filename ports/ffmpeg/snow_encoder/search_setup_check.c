/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "search_setup_api.h"
#include <stdio.h>

static uint64_t reference, saved[3];

static uint64_t packed(int x, int y)
{
    return (uint16_t)x | (uint64_t)(uint16_t)y << 16;
}

bool vses_node(uint64_t job, uint64_t at, uint64_t *mv)
{
    switch (at) {
    case UINT64_MAX: *mv = 0; break;
    case 8:  *mv = packed(200, -99); break;
    case 10: *mv = packed(-200, 500); break;
    case 13: *mv = packed(-300, 100); break;
    case 14: *mv = packed(-1, 2); break;
    case 15: *mv = packed(3, -4); break;
    default: return false;
    }
    return true;
}

bool vses_parameters(uint64_t job, uint64_t *lambda, uint64_t *lambda2,
                     uint64_t *cmp, uint64_t *sub, uint64_t *mb)
{
    *lambda = 256;
    *lambda2 = 1792;
    *cmp = 0x100;
    *sub = 11;
    *mb = 1;
    return true;
}

bool vses_previous(uint64_t job, uint64_t current, uint64_t right, uint64_t bottom)
{
    return current == packed(-1, 2) && right == packed(3, -4) && bottom == 0;
}

bool vses_limits(uint64_t job, uint64_t xmin, uint64_t xmax, uint64_t ymin, uint64_t ymax,
                 uint64_t penalty, uint64_t sub, uint64_t mb)
{
    return (int64_t)xmin == -29 && xmax == 29 && (int64_t)ymin == -29 && ymax == 13 &&
           penalty == 2 && sub == 8 && mb == 14;
}

bool vses_predictors(uint64_t job, uint64_t left, uint64_t top, uint64_t right,
                     uint64_t median, uint64_t center)
{
    return left == packed(-300, 52) && top == packed(116, -99) &&
           right == packed(-116, 52) && median == packed(-116, 52) && center == median;
}

bool vses_strides(uint64_t job, uint64_t *pitch, uint64_t *chroma,
                  uint64_t *ref_pitch, uint64_t *ref_chroma, uint64_t *hs, uint64_t *vs)
{
    *pitch = *ref_pitch = 100;
    *chroma = *ref_chroma = 56;
    *hs = *vs = 1;
    return true;
}

bool vses_reference(uint64_t job, uint64_t ref, uint64_t p, uint64_t src, uint64_t target)
{
    reference = ref;
    return src == (p ? 456 : 1616) && target == src;
}

bool vses_epzs(uint64_t job, uint64_t scale, uint64_t level, uint64_t width,
               uint64_t *x, uint64_t *y, uint64_t *score)
{
    *x = reference;
    *y = 7;
    *score = 53;
    return scale == 16384 && level == 0 && width == 16;
}

bool vses_subpel(uint64_t job, uint64_t x, uint64_t y, uint64_t score,
                 uint64_t level, uint64_t width, uint64_t *vx, uint64_t *vy)
{
    *vx = 0 - 4*x;
    *vy = 31;
    return x == reference && y == 7 && score == 53 && level == 0 && width == 16;
}

bool vses_score(uint64_t job, uint64_t x, uint64_t y, uint64_t level, uint64_t width, uint64_t *score)
{
    const unsigned costs[] = {40, 30, 26};
    *score = costs[reference];
    return x == 0-4*reference && y == 31 && level == 0 && width == 16;
}

bool vses_store(uint64_t job, uint64_t ref, uint64_t at, uint64_t x, uint64_t y, uint64_t score)
{
    saved[ref] = score;
    return at == 14 && x == 0-4*ref && y == 31;
}

int main(void)
{
    uint64_t x, y, ref, score;
    if (!vive_snow_search_motion(0, 0, 1, 1, 6, 4, 1, 1, 1024, 3, &x, &y, &ref, &score)) return 1;
    if ((int64_t)x != -4 || y != 31 || ref != 1 || score != 34 ||
        saved[0] != 40 || saved[1] != 34 || saved[2] != 34) return 1;
    puts("Snow EPZS: clipped spatial predictors, temporal neighbors, plane origins and first reference at tied cost matched");
    return 0;
}
