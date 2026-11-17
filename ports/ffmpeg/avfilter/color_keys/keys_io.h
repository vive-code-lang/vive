/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdatomic.h>
#include "libavfilter/filters.h"
#include "keys_host.h"
#define VIVE_PLANE_ROWS vive_key_rows_within
#include "vive_filter_view.h"

typedef struct KeyFrame {
    AVFilterContext *ctx;
    AVFrame *frame;
    const ViveKeyOptions *opts;
    VivePlaneView packed, u, v, alpha;
    uint64_t geometry[8];
    bool alpha_alias;
    atomic_int failure;
} KeyFrame;

static size_t key_span(const VivePlaneView *v)
{
    const size_t pitch = v->stride < 0 ? -(int64_t)v->stride : v->stride;
    return v->rows ? (v->rows - 1) * pitch + v->width : 0;
}

static bool key_overlap(uintptr_t a, size_t alen, uintptr_t b, size_t blen)
{
    return alen && blen && (a <= b ? b - a < alen : a - b < blen);
}

static bool key_repeats(const VivePlaneView *v)
{
    return v->rows > 1 && (size_t)FFABS((int64_t)v->stride) < v->width;
}

static uint8_t *key_row(const VivePlaneView *view, size_t y)
{
    return view->top + (ptrdiff_t)y * view->stride;
}

bool vkeys_process_row(uint64_t raw, uint64_t y, uint8_t *state, size_t state_size)
{
    KeyFrame *f = (KeyFrame *)(uintptr_t)raw;
    const ViveKeyOptions *s = f->opts;
    if (s->mode <= VKEY_RGB_HOLD)
        return vive_key_rgb_row(key_row(&f->packed, y), f->packed.width, f->frame->width,
                                s->mapping, s->rgba, s->depth, s->similarity, s->blend,
                                s->mode == VKEY_RGB_HOLD, HAVE_BIGENDIAN);
    if (s->mode == VKEY_CHROMA_HOLD) {
        if (!f->u.width)
            return true;
        uint8_t *u = key_row(&f->u, y), *v = key_row(&f->v, y);
        const size_t w = f->u.width, count = w >> (s->depth > 8);
        if (key_overlap((uintptr_t)u, w, (uintptr_t)v, w)) {
            const uintptr_t lo = FFMIN((uintptr_t)u, (uintptr_t)v);
            const uintptr_t hi = FFMAX((uintptr_t)u, (uintptr_t)v);
            return vive_key_hold_shared_row((uint8_t *)lo, hi - lo + w, NULL, 0,
                    (uintptr_t)u - lo, (uintptr_t)v - lo, count, s->u, s->v, s->depth,
                    s->similarity, s->blend, HAVE_BIGENDIAN);
        }
        return vive_key_hold_row(u, w, v, w, 0, 0, count, s->u, s->v, s->depth,
                                 s->similarity, s->blend, HAVE_BIGENDIAN);
    }
    uint8_t *alpha = key_row(&f->alpha, y);
    const uint8_t *u = (const uint8_t *)f->u.low, *v = (const uint8_t *)f->v.low;
    const uint8_t *geom = (const uint8_t *)f->geometry;
    const size_t un = key_span(&f->u), vn = key_span(&f->v);
    if (!f->alpha_alias)
        return vive_key_chroma_row(u, un, v, vn, geom, sizeof(f->geometry), state, state_size,
                alpha, f->alpha.width, y, s->u, s->v, s->depth, s->similarity, s->blend, HAVE_BIGENDIAN);
    /* End the read loans before writing an alpha byte that can feed the next window. */
    for (int x = 0; x < f->frame->width; x++) {
        uint64_t sample;
        if (!vive_key_chroma_pixel(u, un, v, vn, geom, sizeof(f->geometry), state, state_size,
                x, y, s->u, s->v, s->depth, s->similarity, s->blend, HAVE_BIGENDIAN, &sample))
            return false;
        if (s->depth > 8) AV_WN16(alpha + x * 2, sample);
        else alpha[x] = sample;
    }
    return true;
}

static int key_slice_job(AVFilterContext *ctx, void *opaque, int index, int jobs)
{
    KeyFrame *f = opaque;
    uint64_t distances[9];
    if (!vive_key_slice((uintptr_t)f, (uint8_t *)distances, sizeof(distances), f->opts->mode,
                        f->frame->height, f->opts->vs, index, jobs)) {
        atomic_store(&f->failure, AVERROR_BUG);
        return AVERROR_BUG;
    }
    return 0;
}

bool vkeys_serial_slice(uint64_t raw, uint64_t index, uint64_t jobs, uint64_t *status)
{
    KeyFrame *f = (KeyFrame *)(uintptr_t)raw;
    *status = key_slice_job(f->ctx, f, index, jobs);
    return true;
}

bool vkeys_execute(uint64_t raw, uint64_t jobs, uint64_t *status)
{
    KeyFrame *f = (KeyFrame *)(uintptr_t)raw;
    int ret = ff_filter_execute(f->ctx, key_slice_job, f, NULL, jobs);
    *status = ret ? ret : atomic_load(&f->failure);
    return true;
}

bool vkeys_publish(uint64_t raw, uint64_t straight, uint64_t *status)
{
    KeyFrame *f = (KeyFrame *)(uintptr_t)raw;
    AVFilterLink *out = f->ctx->outputs[0];
    if (straight)
        f->frame->alpha_mode = out->alpha_mode;
    *status = ff_filter_frame(out, f->frame);
    f->frame = NULL;
    return true;
}

int ff_vive_color_keys_frame(AVFilterLink *in, AVFrame *frame, const ViveKeyOptions *opts)
{
    KeyFrame f = { .ctx = in->dst, .frame = frame, .opts = opts };
    uint64_t packed, chroma, rows, alpha, status = AVERROR_INVALIDDATA;
    const enum VivePlaneAccess write = VIVE_PLANE_SERIAL_WRITE;
    const enum VivePlaneAccess access = opts->mode == VKEY_CHROMA_HOLD ? write : VIVE_PLANE_READ;
    if (vive_key_plane_extent(opts->mode, frame->width, frame->height, opts->depth, opts->hs, opts->vs,
                              &packed, &chroma, &rows, &alpha) &&
        ff_vive_project_plane(&f.packed, frame, 0, packed, frame->height, write) &&
        ff_vive_project_plane(&f.u, frame, 1, chroma, rows, access) &&
        ff_vive_project_plane(&f.v, frame, 2, chroma, rows, access) &&
        ff_vive_project_plane(&f.alpha, frame, 3, alpha, frame->height, write)) {
        const uint64_t geometry[] = {frame->width, frame->height, opts->hs, opts->vs,
            (uintptr_t)f.u.top - f.u.low, (uintptr_t)f.v.top - f.v.low, (int64_t)f.u.stride, (int64_t)f.v.stride};
        memcpy(f.geometry, geometry, sizeof(geometry));
        f.alpha_alias = key_overlap(f.alpha.low, key_span(&f.alpha), f.u.low, key_span(&f.u)) ||
                        key_overlap(f.alpha.low, key_span(&f.alpha), f.v.low, key_span(&f.v));
        bool serial = f.alpha_alias || key_repeats(&f.packed) || key_repeats(&f.alpha) ||
                      (opts->mode == VKEY_CHROMA_HOLD && (key_repeats(&f.u) || key_repeats(&f.v) ||
                       key_overlap(f.u.low, key_span(&f.u), f.v.low, key_span(&f.v))));
        if (!vive_key_frame((uintptr_t)&f, opts->mode, frame->height, ff_filter_get_nb_threads(f.ctx),
                            serial, &status))
            status = AVERROR_BUG;
    }
    av_frame_free(&f.frame);
    return (int)(int64_t)status;
}
