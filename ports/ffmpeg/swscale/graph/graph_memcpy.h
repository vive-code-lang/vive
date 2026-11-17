/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "graph_copy.h"

typedef struct ViveGraphPlanes { uint64_t index, fill, count; } ViveGraphPlanes;

typedef struct ViveGraphPlaneRun { const SwsOpExec *exec; int y, rows, width; } ViveGraphPlaneRun;

static int vive_graph_plane_at(const SwsFrame *f, const uint8_t *data, ptrdiff_t pitch, int y)
{
    if (f)
        for (int i = 0; i < 4 && f->data[i]; i++) {
            ptrdiff_t row = y >> ff_fmt_vshift(f->format, i);
            if (f->linesize[i] == pitch && f->data[i] + row * pitch == data) return i;
        }
    return -1;
}

bool ff_vive_sws_graph_plane_copy(uint64_t state, uint64_t out, uint64_t in)
{
    const ViveGraphPlaneRun *r = (const void *)(uintptr_t)state;
    const SwsOpExec *e = r->exec;
    int ss = e->in_stride[in], ds = e->out_stride[out];
    int sp = vive_graph_plane_at(e->in_frame, e->in[in], ss, r->y);
    int dp = vive_graph_plane_at(e->out_frame, e->out[out], ds, r->y);
    size_t bytes = ss == ds ? sws_graph_pitch(ds) : (size_t)r->width;
    if (sp >= 0 && dp >= 0) {
        vive_graph_copy_rows(e->out_frame, e->in_frame, dp, sp, r->y, r->rows,
                             e->height, r->width, bytes);
    } else {
        sws_graph_transfer(e->in[in], ss, e->out[out], ds, bytes, r->rows, 0);
    }
    return true;
}

bool ff_vive_sws_graph_plane_fill(uint64_t state, uint64_t out, uint64_t value)
{
    const ViveGraphPlaneRun *r = (const void *)(uintptr_t)state;
    const SwsOpExec *e = r->exec;
    uint8_t color = value, *dst = e->out[out];
    int ds = e->out_stride[out];
    int p = vive_graph_plane_at(e->out_frame, dst, ds, r->y);
    size_t width = p < 0 ? sws_graph_pitch(ds) : vive_graph_plane_pitch(e->out_frame, p, e->height, r->width);
    ptrdiff_t last = (ptrdiff_t)(r->rows - 1) * ds, low = FFMIN(last, 0);
    size_t head = p < 0 ? width : vive_graph_available_row(e->out_frame, p, dst, e->height, r->width, width);
    size_t tail = p < 0 ? width : vive_graph_available_row(e->out_frame, p, dst + last, e->height, r->width, width);
    if (width == sws_graph_pitch(ds) && head == width && tail == width) {
        av_assert0(vive_sws_graph_clear(dst + low, width * r->rows, &color, 1));
    } else {
        for (int i = 0; i < r->rows; i++) {
            size_t bytes = i == 0 ? head : i + 1 == r->rows ? tail : width;
            av_assert0(vive_sws_graph_fill_plane(&color, 1, dst + (ptrdiff_t)i * ds, bytes, 0, ds, bytes, 1));
        }
    }
    return true;
}

static void process(const SwsOpExec *exec, const void *priv, int x0, int y0, int x1, int y1)
{
    const ViveGraphPlanes *p = priv;
    av_assert1(x0 == 0 && x1 == exec->width);
    if (y0 == y1) return;
    ViveGraphPlaneRun r = {exec, y0, y1 - y0, x1 * exec->block_size_out};
    av_assert0(vive_sws_graph_plane_program((uintptr_t)&r, p->index, p->fill, p->count));
}

static int compile(SwsContext *ctx, SwsOpList *ops, SwsCompiledOp *out)
{
    ViveGraphPlanes p;
    if (!vive_sws_graph_plan((uintptr_t)ops->ops, ops->num_ops, &p.index, &p.fill, &p.count))
        return AVERROR(ENOTSUP);
    *out = (SwsCompiledOp){ .slice_align = 1, .block_size = 1, .func = process,
                            .priv = av_memdup(&p, sizeof(p)), .free = av_free };
    return out->priv ? 0 : AVERROR(ENOMEM);
}
