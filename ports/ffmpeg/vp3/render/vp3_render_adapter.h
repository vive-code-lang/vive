/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg VP3/VP4/Theora decoder, Copyright (C) 2003-2004 The FFmpeg project and 2019 Peter Ross. */
#ifdef VIVE_VP3_RENDER_LOCAL
#include VIVE_VP3_RENDER_LOCAL
#else
#include "vp3_render_vive.h"
#endif

typedef struct {
    Vp3DecodeContext *s;
    unsigned plane;
} VP3RenderJob;

static ptrdiff_t vp3r_stride(const VP3RenderJob *r)
{
    ptrdiff_t stride = r->s->current_frame.f->linesize[r->plane];
    return r->s->flipped_image ? stride : -stride;
}

static uint8_t *vp3r_pixels(const VP3RenderJob *r, const AVFrame *f)
{
    if (!f) f = r->s->current_frame.f;
    return f->data[r->plane] + r->s->data_offset[r->plane];
}

static const uint8_t *vp3r_source(const VP3RenderJob *r, int ref, int x, int y)
{
    const AVFrame *f = ref ? r->s->golden_frame.f : r->s->last_frame.f;
    return vp3r_pixels(r, f) + y * vp3r_stride(r) + x;
}

static uint8_t *vp3r_block(const VP3RenderJob *r, unsigned x, unsigned y)
{
    return vp3r_pixels(r, r->s->current_frame.f) + 8 * ((ptrdiff_t)y * vp3r_stride(r) + x);
}

bool ff_vp3r_edge(uint64_t job, uint64_t ref, uint64_t x, uint64_t y, uint8_t *dst, size_t length,
                  uint64_t origin, uint64_t pitch, uint64_t size)
{
    const VP3RenderJob *r = (void *)(uintptr_t)job;
    const Vp3DecodeContext *s = r->s;
    s->vdsp.emulated_edge_mc(dst + origin, vp3r_source(r, ref, x, y), (ptrdiff_t)pitch, vp3r_stride(r),
                             size, size, (int)x, (int)y, s->width >> (r->plane && s->chroma_x_shift),
                             s->height >> (r->plane && s->chroma_y_shift));
    return true;
}

bool ff_vp3r_predict(uint64_t job, uint64_t ref, uint64_t sx, uint64_t sy, uint64_t x, uint64_t y,
                     uint64_t phase, uint64_t cross, const uint8_t *temp, size_t length, uint64_t origin)
{
    const VP3RenderJob *r = (void *)(uintptr_t)job;
    uint8_t *dst = vp3r_block(r, x, y);
    const uint8_t *src = ref == 2 ? temp + origin : vp3r_source(r, ref, sx, sy);
    ptrdiff_t stride = vp3r_stride(r);
    if (phase == 4)
        r->s->hdsp.put_pixels_tab[1][0](dst, src, stride, 8);
    else if (phase == 3)
        r->s->vp3dsp.put_no_rnd_pixels_l2(dst, src + cross, src + stride + 1 - cross, stride, 8);
    else
        r->s->hdsp.put_no_rnd_pixels_tab[1][phase](dst, src, stride, 8);
    return true;
}

bool ff_vp3r_await(uint64_t job, uint64_t ref, uint64_t row)
{
    const VP3RenderJob *r = (void *)(uintptr_t)job;
    ff_progress_frame_await(ref ? &r->s->golden_frame : &r->s->last_frame, row);
    return true;
}

bool ff_vp3r_transform(uint64_t job, uint64_t x, uint64_t y, uint64_t kind, uint8_t *block, size_t length)
{
    const VP3RenderJob *r = (void *)(uintptr_t)job;
    VP3DSPContext *d = &r->s->vp3dsp;
    (kind == 0 ? d->idct_put : kind == 1 ? d->idct_add : d->idct_dc_add)
            (vp3r_block(r, x, y), vp3r_stride(r), (int16_t *)block);
    return true;
}

bool ff_vp3r_frame_filter(uint64_t job, uint64_t x, uint64_t y, uint64_t vertical)
{
    const VP3RenderJob *r = (void *)(uintptr_t)job;
    (vertical ? r->s->vp3dsp.v_loop_filter : r->s->vp3dsp.h_loop_filter)
            (vp3r_block(r, x, y), vp3r_stride(r), r->s->bounding_values_array + 127);
    return true;
}

bool ff_vp3r_overflow(uint64_t job)
{
    const VP3RenderJob *r = (void *)(uintptr_t)job;
    av_log(r->s->avctx, AV_LOG_ERROR, "Coefficient index overflow\n");
    return true;
}

bool ff_vp3r_report(uint64_t job, uint64_t row)
{
    const VP3RenderJob *r = (void *)(uintptr_t)job;
    ff_progress_frame_report(&r->s->current_frame, (int)row);
    return true;
}

bool ff_vp3r_draw(uint64_t job, uint64_t next, uint64_t first, uint64_t chroma, uint64_t rows)
{
    VP3RenderJob *r = (void *)(uintptr_t)job;
    Vp3DecodeContext *s = r->s;
    AVFrame *f = s->current_frame.f;
    int offset[AV_NUM_DATA_POINTERS] = { f->linesize[0] * (int)first, f->linesize[1] * (int)chroma,
                                         f->linesize[2] * (int)chroma };
    s->last_slice_end = next;
    emms_c();
    s->avctx->draw_horiz_band(s->avctx, f, offset, first, 3, rows);
    return true;
}

static bool vp3r_threaded(const Vp3DecodeContext *s)
{
    return HAVE_THREADS && (s->avctx->active_thread_type & FF_THREAD_FRAME);
}

bool ff_vp3r_band(uint64_t job, uint64_t y)
{
    const VP3RenderJob *r = (void *)(uintptr_t)job;
    const Vp3DecodeContext *s = r->s;
    return vive_vp3_render_band(job, y, s->height, s->chroma_y_shift, s->flipped_image,
                                vp3r_threaded(s), !!s->avctx->draw_horiz_band, s->last_slice_end);
}

bool ff_vp3r_plane(uint64_t job, uint64_t plane, uint64_t slice)
{
    VP3RenderJob *r = (void *)(uintptr_t)job;
    Vp3DecodeContext *s = r->s;
    uint64_t cursor[64];
    uint8_t tile[12 * 12];
    r->plane = plane;
    int chroma = !!plane, w = s->fragment_width[chroma], h = s->fragment_height[chroma];
    ptrdiff_t stride = vp3r_stride(r), origin = stride < 0 ? -8 * stride : 0;
    for (int i = 0; i < 64; i++) cursor[i] = s->dct_tokens[plane][i] - s->dct_tokens_base;
    bool ok = vive_vp3_render_plane(job, (const uint8_t *)s->all_fragments,
                s->fragment_count * sizeof(*s->all_fragments), (const uint8_t *)s->motion_val[chroma],
                (size_t)w*h*sizeof(*s->motion_val[chroma]), (uint8_t *)s->dct_tokens_base,
                s->fragment_count * (64 * sizeof(int16_t)), (uint8_t *)cursor, sizeof(cursor),
                (uint8_t *)s->block, sizeof(s->block), (const uint8_t *)s->qmat, sizeof(s->qmat),
                s->idct_scantable, sizeof(s->idct_scantable), (const uint8_t *)s->bounding_values_array,
                256 * sizeof(int), tile, sizeof(tile), s->edge_emu_buffer, 8 * FFABS(stride) + 9,
                plane, slice, s->fragment_start[plane], w, h, s->width >> (chroma && s->chroma_x_shift),
                s->height >> (chroma && s->chroma_y_shift), chroma ? s->c_superblock_width : s->y_superblock_width,
                s->chroma_y_shift, s->version, s->skip_loop_filter, !chroma && vp3r_threaded(s),
                origin, (uint64_t)stride, HAVE_BIGENDIAN);
    for (int i = 0; i < 64; i++) s->dct_tokens[plane][i] = s->dct_tokens_base + cursor[i];
    return ok;
}

static void vp3r_apply(Vp3DecodeContext *s, int plane, int start, int end)
{
    VP3RenderJob r = { s, plane };
    av_assert0(vive_vp3_render_filter((uintptr_t)&r, (const uint8_t *)s->all_fragments,
               s->fragment_count * sizeof(*s->all_fragments), s->fragment_start[plane],
               s->fragment_width[!!plane], s->fragment_height[!!plane], start, end));
}

static void vp3r_slice_entry(Vp3DecodeContext *s, int slice)
{
    VP3RenderJob r = { s, 0 };
    av_assert0(vive_vp3_render_slice((uintptr_t)&r, slice, s->c_superblock_height, s->height,
                                     s->chroma_y_shift, CONFIG_GRAY && (s->avctx->flags & AV_CODEC_FLAG_GRAY)));
}

static void vp3r_band_entry(Vp3DecodeContext *s, int y)
{
    VP3RenderJob r = { s, 0 };
    av_assert0(ff_vp3r_band((uintptr_t)&r, y));
}
