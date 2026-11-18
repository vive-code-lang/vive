/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_graph.h>
#include "graph_planes.h"
#include "swscale_avframe_span.h"

typedef struct ViveGraphRun {
    SwsGraph *graph;
    const SwsFrame *src, *dst;
    const AVFrame *external[2];
    SwsFrame staged_input;
    bool staged;
} ViveGraphRun;

bool ff_vive_sws_graph_chroma_anchor(uint64_t location, uint64_t *x, uint64_t *y)
{
    int h, v;
    if (av_chroma_location_enum_to_pos(&h, &v, location) < 0) return false;
    *x = h; *y = v;
    return true;
}

bool ff_vive_sws_graph_select_pass(uint64_t state, uint64_t index, uint64_t *height,
                                   uint64_t *slices, uint64_t *setup)
{
    ViveGraphRun *r = (void *)(uintptr_t)state;
    const SwsPass *pass = r->graph->passes[index];
    r->graph->exec.pass = pass;
    r->graph->exec.input = pass->input ? &pass->input->output->frame :
                           r->staged_input.data[0] ? &r->staged_input : r->src;
    bool intermediate = index + 1 < r->graph->num_passes;
    r->graph->exec.output = intermediate || r->staged ? &pass->output->frame : r->dst;
    *height = pass->height; *slices = pass->num_slices; *setup = pass->setup != NULL;
    return true;
}

bool ff_vive_sws_graph_setup_pass(uint64_t state)
{
    const ViveGraphRun *r = (const void *)(uintptr_t)state;
    const SwsPass *pass = r->graph->exec.pass;
    pass->setup(r->graph->exec.output, r->graph->exec.input, pass);
    return true;
}

bool ff_vive_sws_graph_run_pass(uint64_t state, uint64_t height)
{
    const ViveGraphRun *r = (const void *)(uintptr_t)state;
    const SwsPass *pass = r->graph->exec.pass;
    pass->run(r->graph->exec.output, r->graph->exec.input, 0, height, pass);
    return true;
}

bool ff_vive_sws_graph_workers(uint64_t state, uint64_t slices)
{
    const ViveGraphRun *r = (const void *)(uintptr_t)state;
    avpriv_slicethread_execute(r->graph->slicethread, slices, 0);
    return true;
}

bool ff_vive_sws_graph_field_pitch(uint64_t frame, uint64_t i, uint64_t *pitch)
{
    const SwsFrame *f = (const void *)(uintptr_t)frame;
    *pitch = (int64_t)f->linesize[i];
    return true;
}

bool ff_vive_sws_graph_field_plane(uint64_t frame, uint64_t i, uint64_t offset, uint64_t pitch)
{
    SwsFrame *f = (void *)(uintptr_t)frame;
    if (f->data[i]) f->data[i] += (ptrdiff_t)(int64_t)offset;
    f->linesize[i] = (int64_t)pitch;
    return true;
}

static int pass_alloc_output(SwsPass *pass);
static int frame_alloc_planes(AVFrame *);
static inline int vive_graph_rows(enum AVPixelFormat fmt, int plane, int height)
{
    return AV_CEIL_RSHIFT(height, ff_fmt_vshift(fmt, plane));
}

bool ff_vive_sws_graph_io_plane(uint64_t state, uint64_t side, uint64_t i, uint64_t aligned, uint64_t align,
                                    uint64_t *visible, uint64_t *required, uint64_t *pitch, uint64_t *backed)
{
    const ViveGraphRun *r = (const void *)(uintptr_t)state;
    const AVFrame *f = r->external[side];
    if (i == 1 && av_pix_fmt_desc_get(f->format)->flags & AV_PIX_FMT_FLAG_PAL) {
        *visible = *required = AVPALETTE_SIZE; *pitch = 0; *backed = 1; return true;
    }
    const int bytes = av_image_get_linesize(f->format, f->width, i);
    const int span = FFALIGN(av_image_get_linesize(f->format, aligned, i), align);
    *visible = bytes; *required = span; *pitch = (int64_t)f->linesize[i]; *backed = 1;
    if (span <= bytes) return true;
    const int rows = vive_graph_rows(f->format, i, f->height);
    VivePlaneSpan needed = vive_plane_span(rows, f->linesize[i], span);
    VivePlaneSpan active = vive_plane_span(rows, f->linesize[i], bytes);
    VivePlaneSpan extent = vive_frame_plane_span(f, i, f->data[i], active, needed);
    *backed = vive_plane_span_covers(extent, needed);
    if (!*backed) return true;
    /* Several plane windows can share one ref. A store past one plane
     * must not enter the next plane's visible pixels. */
    uintptr_t base = (uintptr_t)f->data[i] + needed.low, end = base + needed.len;
    for (int n = 0; n < 4 && f->data[n]; n++) {
        if (n == i) continue;
        int b = av_image_get_linesize(f->format, f->width, n);
        int h = vive_graph_rows(f->format, n, f->height);
        if (n == 1 && av_pix_fmt_desc_get(f->format)->flags & AV_PIX_FMT_FLAG_PAL) {
            b = AVPALETTE_SIZE; h = 1;
        }
        VivePlaneSpan other = vive_plane_span(h, f->linesize[n], b);
        uintptr_t p = (uintptr_t)f->data[n] + other.low;
        if (base < p + other.len && p < end) { *backed = 0; break; }
    }
    return true;
}

bool ff_vive_sws_graph_stage_input(uint64_t state, uint64_t *rc)
{
    ViveGraphRun *r = (void *)(uintptr_t)state;
    AVFrame *f = r->graph->staged_input;
    if (!f) {
        f = av_frame_alloc();
        if (!f) { *rc = (int64_t)AVERROR(ENOMEM); return true; }
        f->format = r->src->format; f->width = r->src->width; f->height = r->src->height;
        int ret = frame_alloc_planes(f);
        if (ret < 0) { av_frame_free(&f); *rc = (int64_t)ret; return true; }
        r->graph->staged_input = f;
    }
    ff_sws_frame_from_avframe(&r->staged_input, f);
    *rc = 0;
    return true;
}

bool ff_vive_sws_graph_stage_output(uint64_t state, uint64_t *rc)
{
    ViveGraphRun *r = (void *)(uintptr_t)state;
    SwsPass *last = r->graph->passes[r->graph->num_passes - 1];
    int ret = pass_alloc_output(last);
    r->staged = !ret;
    *rc = (int64_t)ret;
    return true;
}

bool ff_vive_sws_graph_copy_visible(uint64_t state, uint64_t side, uint64_t i)
{
    const ViveGraphRun *r = (const void *)(uintptr_t)state;
    const SwsPass *last = r->graph->passes[r->graph->num_passes - 1];
    const SwsFrame *src = side ? &last->output->frame : r->src;
    const SwsFrame *dst = side ? r->dst : &r->staged_input;
    bool palette = i == 1 && (av_pix_fmt_desc_get(dst->format)->flags & AV_PIX_FMT_FLAG_PAL);
    const int w = palette ? AVPALETTE_SIZE : av_image_get_linesize(dst->format, dst->width, i);
    const int h = palette ? 1 : vive_graph_rows(dst->format, i, side ? dst->height : src->height);
    sws_graph_transfer(src->data[i], src->linesize[i], dst->data[i], dst->linesize[i], w, h, 0);
    return true;
}
