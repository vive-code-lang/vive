/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "graph_planes.h"

typedef struct ViveGraphSetup {
    SwsOpPass *p;
    const SwsFrame *frame[2];
    const AVPixFmtDescriptor *format[2];
} ViveGraphSetup;

static inline int vive_graph_plane_index(const SwsOpPass *p, int side, int i)
{
    return side ? p->idx_out[i] : p->idx_in[i];
}

bool ff_vive_sws_graph_setup_plane(uint64_t state, uint64_t side, uint64_t i, uint64_t *plane,
                                   uint64_t *x, uint64_t *y)
{
    const ViveGraphSetup *s = (const void *)(uintptr_t)state;
    *plane = vive_graph_plane_index(s->p, side, i);
    *x = s->format[side]->log2_chroma_w; *y = s->format[side]->log2_chroma_h;
    return true;
}

bool ff_vive_sws_graph_bind_plane(uint64_t state, uint64_t side, uint64_t i, uint64_t x, uint64_t y)
{
    const ViveGraphSetup *s = (const void *)(uintptr_t)state;
    SwsOpExec *e = &s->p->exec_base;
    int p = vive_graph_plane_index(s->p, side, i);
    if (side) {
        e->out[i] = s->frame[1]->data[p]; e->out_stride[i] = s->frame[1]->linesize[p];
        e->out_sub_x[i] = x; e->out_sub_y[i] = y;
    } else {
        e->in[i] = s->frame[0]->data[p]; e->in_stride[i] = s->frame[0]->linesize[p];
        e->in_sub_x[i] = x; e->in_sub_y[i] = y;
    }
    return true;
}

bool ff_vive_sws_graph_stride(uint64_t state, uint64_t side, uint64_t i, uint64_t *stride)
{
    const ViveGraphSetup *s = (const void *)(uintptr_t)state;
    *stride = side ? s->p->exec_base.out_stride[i] : s->p->exec_base.in_stride[i];
    return true;
}

bool ff_vive_sws_graph_bump(uint64_t state, uint64_t side, uint64_t i, uint64_t bump)
{
    const ViveGraphSetup *s = (const void *)(uintptr_t)state;
    if (side) s->p->exec_base.out_bump[i] = (int64_t)bump;
    else      s->p->exec_base.in_bump[i] = (int64_t)bump;
    return true;
}

bool ff_vive_sws_graph_geometry(uint64_t state, uint64_t blocks, uint64_t prefix)
{
    SwsOpPass *p = ((const ViveGraphSetup *)(uintptr_t)state)->p;
    p->num_blocks = blocks; p->direct_blocks = prefix;
    return true;
}

typedef struct ViveGraphExec { const SwsOpPass *p; SwsOpExec *e; } ViveGraphExec;
typedef uint8_t ViveGraphTailPlanes[2][4][sizeof(uint32_t[128])];
typedef struct ViveGraphTail {
    ViveGraphExec *run;
    ViveGraphTailPlanes *tmp;
    int row, block, read, write;
    const uint8_t *src[4];
    uint8_t *dst[4];
} ViveGraphTail;

bool ff_vive_sws_graph_rect(uint64_t state, uint64_t bx, uint64_t y, uint64_t end_block, uint64_t end_y)
{
    const ViveGraphExec *run = (const void *)(uintptr_t)state;
    get_row_data(run->p, y, run->e->in, run->e->out);
    run->p->comp.func(run->e, run->p->comp.priv, bx, y, end_block, end_y);
    return true;
}

bool ff_vive_sws_graph_stage_plane(uint64_t state, uint64_t side, uint64_t i)
{
    ViveGraphTail *t = (void *)(uintptr_t)state;
    const SwsOpExec *base = &t->run->p->exec_base;
    SwsOpExec *e = t->run->e;
    if (side) {
        ptrdiff_t row = t->row >> base->out_sub_y[i];
        ptrdiff_t off = ((ptrdiff_t)t->block * base->block_size_out) >> base->out_sub_x[i];
        t->dst[i] = base->out[i] + row * base->out_stride[i] + off;
        e->out[i] = (*t->tmp)[1][i]; e->out_stride[i] = sizeof((*t->tmp)[1][i]);
    } else {
        ptrdiff_t row = t->row >> base->in_sub_y[i];
        ptrdiff_t off = ((ptrdiff_t)t->block * base->block_size_in) >> base->in_sub_x[i];
        t->src[i] = base->in[i] + row * base->in_stride[i] + off;
        e->in[i] = (*t->tmp)[0][i]; e->in_stride[i] = sizeof((*t->tmp)[0][i]);
    }
    return true;
}

bool ff_vive_sws_graph_copy_plane(uint64_t state, uint64_t side, uint64_t i)
{
    const ViveGraphTail *t = (const void *)(uintptr_t)state;
    const SwsOpExec *e = &t->run->p->exec_base;
    int width = side ? AV_CEIL_RSHIFT(t->write, e->out_sub_x[i]) : AV_CEIL_RSHIFT(t->read, e->in_sub_x[i]);
    const uint8_t *src = side ? (*t->tmp)[1][i] : t->src[i];
    uint8_t *dst = side ? t->dst[i] : (*t->tmp)[0][i];
    sws_graph_transfer(src, width, dst, width, width, 1, 0);
    return true;
}

bool ff_vive_sws_graph_tail_kernel(uint64_t state)
{
    const ViveGraphTail *t = (const void *)(uintptr_t)state;
    const SwsOpPass *p = t->run->p;
    p->comp.func(t->run->e, p->comp.priv, t->block, t->row, t->block + 1, t->row + 1);
    return true;
}

bool ff_vive_sws_graph_fringe(uint64_t state, uint64_t block, uint64_t row, uint64_t read, uint64_t write)
{
    ViveGraphExec *r = (void *)(uintptr_t)state;
    DECLARE_ALIGNED_64(ViveGraphTailPlanes, scratch) = {0};
    ViveGraphTail tail = {.run = r, .tmp = &scratch, .row = row, .block = block, .read = read, .write = write};
    return vive_sws_graph_tail_block((uintptr_t)&tail, r->p->planes_in, r->p->planes_out);
}
