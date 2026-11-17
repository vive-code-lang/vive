/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include MVS_IMPLEMENTATION

typedef struct ObservedNeighbour { int x, y, before, first, cached; } ObservedNeighbour;
void OBSERVE(const VVCLocalContext *lc, int require_mer, ObservedNeighbour output[7]);

void OBSERVE(const VVCLocalContext *lc, int require_mer, ObservedNeighbour output[7])
{
    NeighbourContext ctx;
    init_neighbour_context(&ctx, lc);
    for (int i = 0; i < NUM_NBS; i++) {
        Neighbour *n = &ctx.neighbours[i];
        output[i].x = n->x;
        output[i].y = n->y;
        output[i].before = n->checked;
        output[i].first = check_available(n, lc, require_mer);
        output[i].cached = check_available(n, lc, !require_mer);
    }
}
