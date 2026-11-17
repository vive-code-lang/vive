/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_H274_LOCAL
#include VIVE_H274_LOCAL
#else
#include "vive_h274.h"
#endif
#include "overlap_view.h"
typedef struct H274FilmFrames {
    AVFrame *out;
    const AVFrame *in;
    const AVFilmGrainH274Params *model;
} H274FilmFrames;

static H274FilmGrainDatabase vive_grain_db;
static AVMutex vive_grain_mutex = AV_MUTEX_INITIALIZER;
static uint8_t vive_grain_tmp[64 * 64 * 2];

bool ff_vfg_cached(uint64_t group, uint64_t acquire, uint64_t *bits)
{
    if (acquire)
        *bits = atomic_load_explicit(&vive_grain_db.residency[group], memory_order_acquire);
    else
        *bits = atomic_load_explicit(&vive_grain_db.residency[group], memory_order_relaxed);
    return true;
}

bool ff_vfg_lock(void) { ff_mutex_lock(&vive_grain_mutex); return true; }
bool ff_vfg_unlock(void) { ff_mutex_unlock(&vive_grain_mutex); return true; }

bool ff_vfg_publish(uint64_t group, uint64_t bits)
{
    atomic_store_explicit(&vive_grain_db.residency[group], (uint32_t)bits, memory_order_release);
    return true;
}

bool ff_vfg_make(uint64_t h, uint64_t v)
{
    return vive_h274_pattern((uint8_t *)vive_grain_db.db[h][v], sizeof(vive_grain_db.db[h][v]),
                             vive_grain_tmp, sizeof(vive_grain_tmp), (const uint8_t *)Gaussian_LUT,
                             sizeof(Gaussian_LUT), (const uint8_t *)R64T, sizeof(R64T),
                             (const uint8_t *)Seed_LUT, sizeof(Seed_LUT), h, v, HAVE_BIGENDIAN);
}

bool ff_vfg_render(uint8_t *dst, size_t bytes, uint64_t at, uint64_t stride, uint64_t h,
                   uint64_t v, uint64_t offset, uint64_t scale, uint64_t shift, uint64_t deblock)
{
    return vive_h274_render(dst, bytes, (const uint8_t *)vive_grain_db.db[h][v],
                            sizeof(vive_grain_db.db[h][v]), at, stride, offset, scale, shift, deblock);
}

bool ff_vfg_component(uint64_t ctx, uint64_t c, uint64_t *present, uint64_t *count, uint64_t *shift)
{
    const AVFilmGrainH274Params *p = ((H274FilmFrames *)(uintptr_t)ctx)->model;
    *present = p->component_model_present[c];
    *count = p->num_intensity_intervals[c];
    *shift = p->log2_scale_factor;
    return true;
}

bool ff_vfg_yuv_frame(uint64_t ctx, uint64_t *supported)
{
    const H274FilmFrames *f = (const H274FilmFrames *)(uintptr_t)ctx;
    av_assert1(f->out->format == f->in->format);
    *supported = f->in->format == AV_PIX_FMT_YUV420P;
    return true;
}

bool ff_vfg_shape(uint64_t ctx, uint64_t *width, uint64_t *height)
{
    const AVFrame *frame = ((const H274FilmFrames *)(uintptr_t)ctx)->out;
    *width = frame->width;
    *height = frame->height;
    return true;
}

typedef struct H274GrainWindow {
    uint8_t *data;
    size_t size, first;
} H274GrainWindow;

/* AVFrame rows can be presented bottom first. Surface indexes one complete
 * byte span for the caller's 8x8 padded blocks, starting at first. */
static H274GrainWindow h274_grain_window(uint8_t *data, ptrdiff_t stride, size_t cols, size_t rows)
{
    if (!cols || !rows)
        return (H274GrainWindow){ data, 0, 0 };
    ptrdiff_t last = (ptrdiff_t)(rows - 1) * stride;
    size_t before = last < 0 ? (size_t)-last : 0;
    return (H274GrainWindow){ data - before, before + (last > 0 ? (size_t)last : 0) + cols, before };
}

bool ff_vfg_plane(uint64_t ctx, uint64_t c, uint64_t width, uint64_t height, uint64_t cols,
                  uint64_t rows, uint64_t present, uint64_t count, uint64_t shift, uint64_t seed)
{
    const H274FilmFrames *f = (const H274FilmFrames *)(uintptr_t)ctx;
    const AVFilmGrainH274Params *p = f->model;
    int in_step = f->in->linesize[c], out_step = f->out->linesize[c];
    H274GrainWindow in = h274_grain_window(f->in->data[c], in_step, cols, rows);
    H274GrainWindow out = h274_grain_window(f->out->data[c], out_step, cols, rows);
    FFViveOverlapView view = ff_vive_overlap_view(in.data, in.size, out.data, out.size);
    return vive_h274_plane(view.prefix, view.before, view.suffix, view.after, out.data, out.size,
                           p->intensity_interval_lower_bound[c], sizeof(p->intensity_interval_lower_bound[c]),
                           p->intensity_interval_upper_bound[c], sizeof(p->intensity_interval_upper_bound[c]),
                           (const uint8_t *)p->comp_model_value[c], sizeof(p->comp_model_value[c]),
                           width, height, in.first, (uint64_t)(int64_t)in_step,
                           out.first, (uint64_t)(int64_t)out_step, present, count, c != 0,
                           HAVE_BIGENDIAN, shift, seed, view.shared, view.middle);
}

int ff_h274_film_grain_params_supported(int model_id, enum AVPixelFormat fmt)
{
    uint64_t supported;
    return vive_h274_supported(model_id, fmt == AV_PIX_FMT_YUV420P, &supported) && supported;
}

int ff_h274_apply_film_grain(AVFrame *out, const AVFrame *in, const AVFilmGrainParams *params)
{
    H274FilmFrames f = { out, in, &params->codec.h274 };
    uint64_t supported;
    av_assert1(params->type == AV_FILM_GRAIN_PARAMS_H274);
    if (!vive_h274_film_grain((const uint8_t *)Seed_LUT, sizeof(Seed_LUT), (uintptr_t)&f,
                              params->seed, f.model->model_id, HAVE_BIGENDIAN, &supported))
        return AVERROR_BUG;
    return supported ? 0 : AVERROR_PATCHWELCOME;
}
