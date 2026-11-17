/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include "libavutil/mem.h"
#include "libavutil/spherical.h"

static uint32_t state = 2016;
static uint32_t number(void)
{
    state = state * UINT32_C(1664525) + UINT32_C(1013904223);
    return state;
}

int main(void)
{
    size_t size = 0xcafe;
    AVSphericalMapping *m = av_spherical_alloc(&size);
    printf("default %zu %d %d %d %d %u %u %u %u %u\n", size, m->projection,
           m->yaw, m->pitch, m->roll, m->bound_left, m->bound_top, m->bound_right,
           m->bound_bottom, m->padding);
    for (int id = -2; id < 10; id++) {
        const char *label = av_spherical_projection_name(id);
        printf("name %d %s %d\n", id, label, av_spherical_projection_name(id) == label);
        for (size_t len = 0; len <= strlen(label); len++) {
            char s[80];
            memcpy(s, label, len);
            s[len] = 0;
            printf("%d ", av_spherical_from_name(s));
            s[len] = '!'; s[len+1] = 0;
            printf("%d ", av_spherical_from_name(s));
        }
        putchar('\n');
    }
    size_t dimensions[] = {0, 1, 17, 720, 4096, UINT32_MAX, (size_t)UINT32_MAX + 1, SIZE_MAX};
    for (unsigned i = 0; i < 2048; i++) {
        size_t w = dimensions[i % 8], h = dimensions[(i / 8) % 8], l, t, r, b;
        m->yaw = (int32_t)number(); m->pitch = (int32_t)number(); m->roll = (int32_t)number();
        m->bound_left = i & 1 ? number() : 0;
        m->bound_top = i & 2 ? number() : 1;
        m->bound_right = i & 4 ? number() : UINT32_MAX - m->bound_left - 1;
        m->bound_bottom = i & 8 ? number() : UINT32_MAX - m->bound_top - 1;
        if (UINT32_MAX - m->bound_right - m->bound_left == 0 ||
            UINT32_MAX - m->bound_bottom - m->bound_top == 0) continue;
        av_spherical_tile_bounds(m, w, h, &l, &t, &r, &b);
        printf("tile %u %zu %zu %zu %zu\n", i, l, t, r, b);
    }
    m->bound_left = 0x11111111; m->bound_top = 0x01000000;
    m->bound_right = 0x20002000; m->bound_bottom = 0x20001000;
    for (unsigned i = 0; i < 256; i++) {
        size_t result[] = {1001, 1002, 1003, 1004};
        av_spherical_tile_bounds(m, 1920, 1080, result + (i & 3), result + (i >> 2 & 3),
                                 result + (i >> 4 & 3), result + (i >> 6));
        printf("alias %u %zu %zu %zu %zu\n", i, result[0], result[1], result[2], result[3]);
    }
    av_free(m);
    size = 0xcafe;
    av_max_alloc(0);
    m = av_spherical_alloc(&size);
    av_max_alloc(SIZE_MAX);
    printf("refused %d %zu\n", !m, size);
    return 0;
}
