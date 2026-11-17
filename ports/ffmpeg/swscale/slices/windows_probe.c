/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libswscale/swscale_internal.h"

static void observe(const SwsSlice *s, uint8_t backing[4][8192])
{
    fwrite(&s->width, sizeof(s->width), 1, stdout);
    for (int p = 0; p < 4; p++) {
        const SwsPlane *plane = &s->plane[p];
        fwrite(&plane->sliceY, sizeof(plane->sliceY), 1, stdout);
        fwrite(&plane->sliceH, sizeof(plane->sliceH), 1, stdout);
        for (int j = 0; j < plane->available_lines; j++) {
            int32_t offset = plane->line[j] ? (int32_t)(plane->line[j] - backing[p]) : -1;
            fwrite(&offset, sizeof(offset), 1, stdout);
        }
    }
}

int main(void)
{
    uint8_t backing[4][8192], *lines[4][16];
    const int stride[] = {47, -19, 23, -53};
    for (int present = 1; present <= 4; present++) {
        for (int relative = 0; relative <= 1; relative++) {
            SwsSlice s = {0};
            uint8_t *planes[4] = {0};
            memset(lines, 0, sizeof(lines));
            for (int p = 0; p < 4; p++) {
                s.plane[p].line = lines[p];
                s.plane[p].available_lines = p == 1 || p == 2 ? 3 : 6;
                if (p < present) planes[p] = backing[p] + 4096;
            }
            const int sequence[][4] = {{0, 2, 0, 1}, {2, 3, 1, 2},
                                       {1, 2, 0, 2}, {8, 11, 4, 6},
                                       {0, 1, 0, 1}, {1, 0, 1, 0}};
            for (int i = 0; i < (int)(sizeof(sequence) / sizeof(*sequence)); i++) {
                const int *a = sequence[i];
                ff_init_slice_from_src(&s, planes, stride, 37, a[0], a[1], a[2], a[3], relative);
                observe(&s, backing);
            }
            const int pivots[][2] = {{0, 0}, {11, 5}, {12, 6}, {19, 10}, {0, 16}, {30, 0}};
            for (int i = 0; i < (int)(sizeof(pivots) / sizeof(*pivots)); i++) {
                ff_rotate_slice(&s, pivots[i][0], pivots[i][1]);
                observe(&s, backing);
            }
        }
    }
    return ferror(stdout) != 0;
}
