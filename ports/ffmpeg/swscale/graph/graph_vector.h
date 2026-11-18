/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_graph.h>

typedef struct ViveGraphPackedShuffle {
    uint8_t mask[16];
    int in, out, vector, load;
} ViveGraphPackedShuffle;

static void vive_graph_shuffle_run(const SwsOpExec *exec, const void *priv, int bx, int y,
                                   int bx_end, int y_end)
{
    const ViveGraphPackedShuffle *s = priv;
    const int blocks = bx_end - bx;
    if (blocks <= 0) return;
    size_t read = (size_t)(blocks - 1) * s->in + s->load;
    size_t written = (size_t)(blocks - 1) * s->out + s->vector;
    for (int row = 0; row < y_end - y; row++) {
        const uint8_t *src = exec->in[0] + row * exec->in_stride[0];
        uint8_t *dst = exec->out[0] + row * exec->out_stride[0];
        av_assert0(vive_sws_graph_shuffle_pixels(s->mask, sizeof(s->mask), src, read, dst, written,
                                                 blocks, s->in, s->out, s->vector, s->load));
    }
}
