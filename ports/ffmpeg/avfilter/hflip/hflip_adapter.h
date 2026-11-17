/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg's native format/graph operations and borrowed AVFrame byte views. */
#include <stdatomic.h>
#include <vive_hflip.h>
#define VIVE_PLANE_ROWS vive_hflip_rows_within
#include <vive_filter_planes.h>

typedef struct HFlipFormats {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
    AVFilterFormats *list;
} HFlipFormats;

typedef struct HFlipView {
    uint8_t *base;
    size_t size, offset;
    int stride;
} HFlipView;

typedef struct HFlipPlane {
    HFlipView input, output;
    int width, height, step;
    bool row_borrows;
} HFlipPlane;

typedef struct HFlipJob {
    AVFilterContext *ctx;
    HFlipPlane plane[4], palette;
    unsigned planes;
    bool has_palette;
    atomic_int failed;
} HFlipJob;

bool ff_vive_hflip_desc(uint64_t fmt, uint64_t *flags, uint64_t *hsub, uint64_t *vsub,
                        uint64_t *first, uint64_t *second)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(fmt);
    if (!d)
        return false;
    *flags = d->flags;
    *hsub = d->log2_chroma_w;
    *vsub = d->log2_chroma_h;
    *first = d->comp[0].plane;
    *second = d->comp[1].plane;
    return true;
}

bool ff_vive_hflip_append(uint64_t job, uint64_t fmt, uint64_t *status)
{
    HFlipFormats *f = (HFlipFormats *)(uintptr_t)job;
    *status = (int64_t)ff_add_format(&f->list, fmt);
    return true;
}

bool ff_vive_hflip_install(uint64_t job, uint64_t *status)
{
    HFlipFormats *f = (HFlipFormats *)(uintptr_t)job;
    *status = (int64_t)ff_set_common_formats2(f->ctx, f->in, f->out, f->list);
    return true;
}

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    HFlipFormats f = { ctx, in, out };
    uint64_t status;
    return vive_hflip_query((uintptr_t)&f, AV_PIX_FMT_FLAG_HWACCEL | AV_PIX_FMT_FLAG_BITSTREAM, &status)
            ? (int)status : AVERROR_BUG;
}

bool ff_vive_hflip_step(uint64_t ctx, uint64_t i, uint64_t *step)
{
    *step = ((FlipContext *)(uintptr_t)ctx)->max_step[i];
    return true;
}

bool ff_vive_hflip_set(uint64_t ctx, uint64_t i, uint64_t width, uint64_t height,
                       uint64_t step, uint64_t group)
{
    FlipContext *s = (FlipContext *)(uintptr_t)ctx;
    s->planewidth[i] = width;
    s->planeheight[i] = height;
    s->max_step[i] = step;
    s->bayer_plus1 = group;
    return true;
}

static int config_props(AVFilterLink *in)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(in->format);
    FlipContext *s = in->dst->priv;
    uint64_t configured;
    av_image_fill_max_pixsteps(s->max_step, NULL, d);
    return vive_hflip_config((uintptr_t)s, in->w, in->h, d->log2_chroma_w, d->log2_chroma_h,
                             d->flags, AV_PIX_FMT_FLAG_BAYER, av_pix_fmt_count_planes(in->format), &configured)
            ? 0 : AVERROR_BUG;
}

/* The physical AVBufferRef supplies capacity. A fully borrowed public AVFrame
 * instead declares its readable extent through data, linesize and geometry. */
static bool project(const AVFrame *f, unsigned index, size_t bytes, unsigned rows,
                    int stride, HFlipView *view)
{
    uintptr_t origin = (uintptr_t)f->data[index];
    uint64_t distance = (uint64_t)(rows - 1) * (stride < 0 ? -(int64_t)stride : stride);
    if (!origin)
        return false;
    view->stride = stride;
    if (!bytes)
        distance = 0;
    else if (f->buf[0] && !ff_vive_plane_owner(f, index, bytes, rows, stride))
        return false;
    view->offset = stride < 0 ? distance : 0;
    if (origin < view->offset || distance > SIZE_MAX - bytes)
        return false;
    view->base = (uint8_t *)(origin - view->offset);
    view->size = distance + bytes;
    return true;
}

bool ff_vive_hflip_alloc(uint64_t job, uint64_t *raw)
{
    AVFilterLink *out = ((HFlipJob *)(uintptr_t)job)->ctx->outputs[0];
    *raw = (uintptr_t)ff_get_video_buffer(out, out->w, out->h);
    return *raw != 0;
}

bool ff_vive_hflip_props(uint64_t dst, uint64_t src, uint64_t *status)
{
    *status = (int64_t)av_frame_copy_props((AVFrame *)(uintptr_t)dst, (AVFrame *)(uintptr_t)src);
    return true;
}

bool ff_vive_hflip_palette_views(uint64_t job, uint64_t src, uint64_t dst)
{
    HFlipJob *j = (HFlipJob *)(uintptr_t)job;
    HFlipPlane *p = &j->palette;
    j->has_palette = true;
    p->width = AVPALETTE_SIZE;
    p->height = p->step = 1;
    return project((AVFrame *)(uintptr_t)src, 1, p->width, 1, 0, &p->input) &&
           project((AVFrame *)(uintptr_t)dst, 1, p->width, 1, 0, &p->output);
}

bool ff_vive_hflip_palette(uint64_t job)
{
    HFlipPlane *p = &((HFlipJob *)(uintptr_t)job)->palette;
    uint64_t copied;
    return vive_hflip_palette(p->input.base, p->input.size, p->output.base, p->output.size,
                              p->input.offset, p->output.offset, &copied);
}

bool ff_vive_hflip_plane(uint64_t job, uint64_t src, uint64_t i, uint64_t *width,
                         uint64_t *height, uint64_t *step, uint64_t *group)
{
    FlipContext *s = ((HFlipJob *)(uintptr_t)job)->ctx->priv;
    const AVFrame *f = (AVFrame *)(uintptr_t)src;
    if (!f->data[i] || !f->linesize[i])
        return false;
    *width = s->planewidth[i];
    *height = s->planeheight[i];
    *step = s->max_step[i];
    *group = s->bayer_plus1;
    return true;
}

bool ff_vive_hflip_attach(uint64_t job, uint64_t i, uint64_t src, uint64_t dst,
                          uint64_t width, uint64_t height, uint64_t step)
{
    HFlipJob *j = (HFlipJob *)(uintptr_t)job;
    HFlipPlane *p = &j->plane[i];
    const AVFrame *in = (AVFrame *)(uintptr_t)src, *out = (AVFrame *)(uintptr_t)dst;
    const size_t bytes = width * step;
    if (!project(in, i, bytes, height, in->linesize[i], &p->input) ||
        !project(out, i, bytes, height, out->linesize[i], &p->output))
        return false;
    p->width = width;
    p->height = height;
    p->step = step;
    j->planes++;
    return true;
}

static int filter_slice(AVFilterContext *ctx, void *arg, int job, int jobs)
{
    HFlipJob *j = arg;
    for (unsigned i = 0; i < j->planes; i++) {
        HFlipPlane *p = &j->plane[i];
        HFlipView *a = &p->input, *b = &p->output;
        uint64_t rows;
        if (p->row_borrows) {
            uint64_t first, stop, bytes = (uint64_t)p->width * p->step;
            if (!vive_hflip_partition(p->height, job, jobs, &first, &stop))
                goto invalid;
            for (uint64_t y = first; y < stop; y++) {
                uint8_t *src = a->base + a->offset + (ptrdiff_t)y * a->stride;
                uint8_t *dst = b->base + b->offset + (ptrdiff_t)y * b->stride;
                if (!vive_hflip_slice(src, bytes, dst, bytes, 0, 0, 0, 0, p->width, p->step, 1, 0, 1, &rows))
                    goto invalid;
            }
        } else if (!vive_hflip_slice(a->base, a->size, b->base, b->size, a->offset, (int64_t)a->stride,
                              b->offset, (int64_t)b->stride, p->width, p->step, p->height, job, jobs, &rows)) {
            goto invalid;
        }
    }
    return 0;
invalid:
    atomic_store(&j->failed, 1);
    return AVERROR_INVALIDDATA;
}

bool ff_vive_hflip_count(uint64_t job, uint64_t *count)
{
    HFlipJob *j = (HFlipJob *)(uintptr_t)job;
    *count = j->planes + j->has_palette;
    return true;
}

static HFlipPlane *plane_slot(HFlipJob *j, unsigned index)
{
    return index < j->planes ? &j->plane[index] : &j->palette;
}

bool ff_vive_hflip_view(uint64_t job, uint64_t index, uint64_t output, uint64_t *base,
                        uint64_t *width, uint64_t *rows, uint64_t *pitch)
{
    HFlipPlane *p = plane_slot((HFlipJob *)(uintptr_t)job, index);
    const HFlipView *v = output ? &p->output : &p->input;
    *base = (uintptr_t)v->base;
    *width = (uint64_t)p->width * p->step;
    *rows = p->height;
    *pitch = v->stride < 0 ? -(int64_t)v->stride : v->stride;
    return true;
}

bool ff_vive_hflip_row_borrow(uint64_t job, uint64_t index, uint64_t kind)
{
    plane_slot((HFlipJob *)(uintptr_t)job, index)->row_borrows = kind;
    return true;
}

bool ff_vive_hflip_execute(uint64_t job, uint64_t jobs)
{
    HFlipJob *j = (HFlipJob *)(uintptr_t)job;
    return ff_filter_execute(j->ctx, filter_slice, j, NULL, jobs) >= 0 && !atomic_load(&j->failed);
}

bool ff_vive_hflip_free(uint64_t raw)
{
    AVFrame *f = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&f);
    return true;
}

bool ff_vive_hflip_send(uint64_t job, uint64_t raw, uint64_t *status)
{
    HFlipJob *j = (HFlipJob *)(uintptr_t)job;
    *status = (int64_t)ff_filter_frame(j->ctx->outputs[0], (AVFrame *)(uintptr_t)raw);
    return true;
}

static int filter_frame(AVFilterLink *inlink, AVFrame *in)
{
    HFlipJob job = { .ctx = inlink->dst };
    uint64_t status;
    return vive_hflip_frame((uintptr_t)&job, (uintptr_t)in, av_pix_fmt_desc_get(inlink->format)->flags & AV_PIX_FMT_FLAG_PAL,
                            inlink->dst->outputs[0]->h, ff_filter_get_nb_threads(inlink->dst),
                            (int64_t)AVERROR(ENOMEM), (int64_t)AVERROR_INVALIDDATA, &status) ? (int)status : AVERROR_BUG;
}
