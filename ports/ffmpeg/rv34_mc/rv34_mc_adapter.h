/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_RV34_MC_LOCAL
#include VIVE_RV34_MC_LOCAL
#else
#include "rv34_mc.h"
#endif

static const uint8_t *rv34_reference(const MpegEncContext *s, int dir, int plane)
{
    return dir ? s->next_pic.data[plane] : s->last_pic.data[plane];
}

static uint8_t *rv34_target(RV34DecContext *r, int weighted, int dir, int plane)
{
    if (!weighted)
        return r->s.dest[plane];
    return plane ? r->tmp_b_block_uv[2 * dir + plane - 1] : r->tmp_b_block_y[dir];
}

bool ff_vive_rv34_vector(uint64_t ctx, uint64_t dir, uint64_t at, uint64_t *x, uint64_t *y)
{
    RV34DecContext *r = (RV34DecContext *)(uintptr_t)ctx;
    const int16_t *mv = r->s.cur_pic.motion_val[dir][at];
    *x = mv[0];
    *y = mv[1];
    return true;
}

bool ff_vive_rv34_await(uint64_t ctx, uint64_t dir, uint64_t row)
{
    const MpegEncContext *s = &((RV34DecContext *)(uintptr_t)ctx)->s;
    if (HAVE_THREADS && (s->avctx->active_thread_type & FF_THREAD_FRAME)) {
        const ThreadProgress *p = dir ? &s->next_pic.ptr->progress : &s->last_pic.ptr->progress;
        ff_thread_progress_await(p, (int)row);
    }
    return true;
}

bool ff_vive_rv34_extend(uint64_t ctx, uint64_t dir, uint64_t plane, uint64_t x,
                         uint64_t y, uint64_t w, uint64_t h, uint64_t width,
                         uint64_t height, uint64_t top)
{
    MpegEncContext *s = &((RV34DecContext *)(uintptr_t)ctx)->s;
    ptrdiff_t pitch = plane ? s->uvlinesize : s->linesize;
    /* FFmpeg accepts the nominal block address, including off-picture coordinates. */
    uintptr_t source = (uintptr_t)rv34_reference(s, dir, plane) + y * (uintptr_t)pitch + x;
    s->vdsp.emulated_edge_mc(s->sc.edge_emu_buffer + (ptrdiff_t)top * pitch, (const uint8_t *)source,
                             pitch, pitch, w, h, (int)x, (int)y, width, height);
    return true;
}

bool ff_vive_rv34_luma(uint64_t ctx, uint64_t dir, uint64_t weighted, uint64_t avg,
                       uint64_t small, uint64_t phase, uint64_t edge, uint64_t sx,
                       uint64_t sy, uint64_t dx, uint64_t dy)
{
    RV34DecContext *r = (RV34DecContext *)(uintptr_t)ctx;
    const ptrdiff_t pitch = r->s.linesize;
    const uint8_t *src = edge ? r->s.sc.edge_emu_buffer : rv34_reference(&r->s, dir, 0);
    uint8_t *dst = rv34_target(r, weighted, dir, 0);
    qpel_mc_func kernel = (avg ? r->rdsp.avg_pixels_tab : r->rdsp.put_pixels_tab)[small][phase];
    kernel(dst + (ptrdiff_t)dy * pitch + dx, src + (ptrdiff_t)sy * pitch + sx, pitch);
    return true;
}

bool ff_vive_rv34_chroma(uint64_t ctx, uint64_t dir, uint64_t weighted, uint64_t avg,
                         uint64_t plane, uint64_t slot, uint64_t fx, uint64_t fy,
                         uint64_t edge, uint64_t sx, uint64_t sy, uint64_t dx,
                         uint64_t dy, uint64_t height)
{
    RV34DecContext *r = (RV34DecContext *)(uintptr_t)ctx;
    const ptrdiff_t pitch = r->s.uvlinesize;
    const uint8_t *src = edge ? r->s.sc.edge_emu_buffer : rv34_reference(&r->s, dir, plane);
    uint8_t *dst = rv34_target(r, weighted, dir, plane);
    h264_chroma_mc_func kernel = (avg ? r->rdsp.avg_chroma_pixels_tab : r->rdsp.put_chroma_pixels_tab)[slot];
    kernel(dst + (ptrdiff_t)dy * pitch + dx, src + (ptrdiff_t)sy * pitch + sx, pitch, height, fx, fy);
    return true;
}

bool ff_vive_rv34_blend(uint64_t ctx, uint64_t plane)
{
    RV34DecContext *r = (RV34DecContext *)(uintptr_t)ctx;
    r->rdsp.rv40_weight_pixels_tab[r->scaled_weight][!!plane](
        r->s.dest[plane], rv34_target(r, 1, 0, plane), rv34_target(r, 1, 1, plane),
        r->weight1, r->weight2, plane ? r->s.uvlinesize : r->s.linesize);
    return true;
}

static void rv34_predict(RV34DecContext *r, int mode, int kind, int x, int y, int mv,
                         int w, int h, int dir)
{
    const MpegEncContext *s = &r->s;
    av_assert0(vive_rv34_mc_predict((uintptr_t)r, mode, kind, s->mb_x, s->mb_y, s->h_edge_pos,
               s->v_edge_pos, s->b8_stride, r->rv30, r->weight1, x, y, mv, w, h, dir));
}

static void rv34_mc_1mv(RV34DecContext *r, int kind, int x, int y, int mv, int w, int h, int dir)
{
    rv34_predict(r, 0, kind, x, y, mv, w, h, dir);
}

static void rv34_mc_2mv(RV34DecContext *r, int kind)
{
    rv34_predict(r, 1, kind, 0, 0, 0, 2, 2, 0);
}

static void rv34_mc_2mv_skip(RV34DecContext *r)
{
    rv34_predict(r, 2, RV34_MB_P_8x8, 0, 0, 0, 1, 1, 0);
}
