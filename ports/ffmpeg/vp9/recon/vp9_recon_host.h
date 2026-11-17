/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_recon.h"

typedef struct VP9ReconPicture {
    VP9TileData *td;
    ptrdiff_t offset[3];
    unsigned bytes;
} VP9ReconPicture;

static uint8_t *vp9_prediction_row(const VP9ReconPicture *job, unsigned plane,
                                   unsigned source, unsigned col, unsigned x,
                                   unsigned sx, uint8_t *inner, ptrdiff_t inner_pitch,
                                   uint8_t *frame, ptrdiff_t frame_pitch)
{
    switch (source) {
    case 1: return inner - inner_pitch;
    case 2: return frame - frame_pitch;
    case 3: return job->td->s->intra_pred_data[plane] + (col * (8 >> sx) + 4 * x) * job->bytes;
    default: return NULL;
    }
}

bool ff_vive_vp9_predict_intra(uint64_t handle, uint64_t plane, uint64_t x, uint64_t y,
                              uint64_t width, uint64_t tx, uint64_t mode)
{
    const VP9ReconPicture *job = (const VP9ReconPicture *)(uintptr_t)handle;
    const VP9TileData *td = job->td;
    const VP9Context *s = td->s;
    const AVFrame *frame = s->s.frames[CUR_FRAME].tf.f;
    const unsigned sx = plane ? s->ss_h : 0, sy = plane ? s->ss_v : 0, bytes = job->bytes;
    const ptrdiff_t inner_pitch = plane ? td->uv_stride : td->y_stride;
    const ptrdiff_t frame_pitch = frame->linesize[!!plane];
    uint64_t pred, flags, ts, cs, ls, top_n, left_n, direct;
    if (!vive_vp9_neighbor_sources(mode, td->col, td->row, td->tile_col_start, x, y, width,
                                  s->cols, s->rows, tx, sx, sy, &pred, &flags, &ts, &cs, &ls, &top_n, &left_n))
        return false;
    uint8_t *inner = td->dst[plane] + 4 * (ptrdiff_t)y * inner_pitch + 4 * x * bytes;
    uint8_t *edge = frame->data[plane] + job->offset[plane] + 4 * (ptrdiff_t)y * frame_pitch + 4 * x * bytes;
    uint8_t *top = vp9_prediction_row(job, plane, ts, td->col, x, sx, inner, inner_pitch, edge, frame_pitch);
    uint8_t *corner = vp9_prediction_row(job, plane, cs, td->col, x, sx, inner, inner_pitch, edge, frame_pitch);
    const uint8_t *left_row = ls ? (ls == 2 ? edge : inner) - bytes : NULL;
    const ptrdiff_t pitch = ls == 2 ? frame_pitch : inner_pitch;
    const ptrdiff_t last = left_n ? (ptrdiff_t)(left_n - 1) * pitch : 0, low = FFMIN(0, last);
    LOCAL_ALIGNED_32(uint8_t, buf, [96]);
    LOCAL_ALIGNED_32(uint8_t, left, [64]);
    uint8_t *a = buf + 32;
    if (!vive_vp9_prepare_edges(top, top_n * bytes, corner ? corner - bytes : NULL, corner ? bytes : 0,
                                left_row ? left_row + low : NULL, left_row ? FFMAX(0, last) - low + bytes : 0,
                                a - bytes, 64 + bytes, left, 64, flags, tx, s->s.h.bpp, HAVE_BIGENDIAN,
                                left_n, -low, pitch, corner && corner == top, &direct))
        return false;
    s->dsp.intra_pred[tx][pred](inner, inner_pitch, left, direct ? top : a);
    return true;
}

bool ff_vive_vp9_inverse_block(uint64_t handle, uint64_t plane, uint64_t x, uint64_t y,
                              uint64_t coeff, uint64_t transform, uint64_t kind, uint64_t count)
{
    const VP9ReconPicture *job = (const VP9ReconPicture *)(uintptr_t)handle;
    const VP9TileData *td = job->td;
    const ptrdiff_t pitch = plane ? td->uv_stride : td->y_stride;
    uint8_t *dst = td->dst[plane] + 4 * (ptrdiff_t)y * pitch + 4 * x * job->bytes;
    int16_t *block = plane ? td->uvblock[plane - 1] : td->block;
    td->s->dsp.itxfm_add[transform][kind](dst, pitch, block + coeff, count);
    return true;
}

bool ff_vive_vp9_compensate(uint64_t handle, uint64_t slot, uint64_t chroma, uint64_t ox, uint64_t oy,
                            uint64_t pw, uint64_t ph, uint64_t bw, uint64_t bh, uint64_t worker,
                            uint64_t vector, uint64_t scaled)
{
    const VP9ReconPicture *job = (const VP9ReconPicture *)(uintptr_t)handle;
    VP9TileData *td = job->td;
    const VP9Context *s = td->s;
    const unsigned ref = td->b->ref[slot], bytes = job->bytes;
    const ProgressFrame *reference = &s->s.refs[s->s.h.refidx[ref]];
    const AVFrame *f = reference->f, *cur = s->s.frames[CUR_FRAME].tf.f;
    const unsigned sx = chroma ? s->ss_h : 0, sy = chroma ? s->ss_v : 0;
    const unsigned rw = (f->width + sx) >> sx, rh = (f->height + sy) >> sy;
    const unsigned x = (td->col << (3 - sx)) + ox, y = (td->row << (3 - sy)) + oy;
    const unsigned is_scaled = scaled && (f->width != cur->width || f->height != cur->height);
    const unsigned stepx = s->mvstep[ref][0], stepy = s->mvstep[ref][1];
    uint64_t ix, iy, mx, my, wait, scratch, pad_x, pad_y, win_w, win_h;
    if (!vive_vp9_reference_region(vector, x, y, ox, oy, pw, ph, bw, bh, s->cols, s->rows,
                                   rw, rh, sx, sy, is_scaled, s->mvscale[ref][0], s->mvscale[ref][1],
                                   stepx, stepy, ARCH_AARCH64 || ARCH_ARM,
                                   &ix, &iy, &mx, &my, &wait, &scratch, &pad_x, &pad_y, &win_w, &win_h))
        return false;
    ff_progress_frame_await(reference, wait);
    const ptrdiff_t dst_pitch = chroma ? td->uv_stride : td->y_stride;
    for (unsigned p = chroma; p <= 2 * chroma; p++) {
        uint8_t *dst = td->dst[p] + (ptrdiff_t)oy * dst_pitch + ox * bytes;
        ptrdiff_t src_pitch = f->linesize[p];
        const uint8_t *src;
        if (scratch) {
            const ptrdiff_t x0 = (int64_t)ix - (ptrdiff_t)pad_x, y0 = (int64_t)iy - (ptrdiff_t)pad_y;
            const uintptr_t nominal = (uintptr_t)f->data[p] + y0 * src_pitch + x0 * bytes;
            s->vdsp.emulated_edge_mc(td->edge_emu_buffer, (const uint8_t *)nominal, scratch, src_pitch,
                                     win_w, win_h, x0, y0, rw, rh);
            src = td->edge_emu_buffer + pad_y * scratch + pad_x * bytes;
            src_pitch = scratch;
        } else {
            src = f->data[p] + (ptrdiff_t)iy * src_pitch + (ptrdiff_t)ix * bytes;
        }
        if (is_scaled)
            s->dsp.smc[worker][td->b->filter][slot](dst, dst_pitch, src, src_pitch, bh, mx, my, stepx, stepy);
        else
            s->dsp.mc[worker][td->b->filter][slot][!!mx][!!my](dst, dst_pitch, src, src_pitch, bh, mx, my);
    }
    return true;
}

static void vp9_reconstruct_picture(VP9TileData *td, ptrdiff_t yoff, ptrdiff_t uvoff, unsigned bytes, int intra)
{
    const VP9Context *s = td->s;
    const VP9Block *b = td->b;
    VP9ReconPicture job = { td, { yoff, uvoff, uvoff }, bytes };
    if (!intra) {
        uint64_t admitted;
        av_assert0(vive_vp9_recon_predict((const uint8_t *)ff_vp9_bwh_tab[0], sizeof(ff_vp9_bwh_tab[0]),
                   (const uint8_t *)b->mv, sizeof(b->mv), b->ref, sizeof(b->ref),
                   (const uint8_t *)s->mvscale, sizeof(s->mvscale), (uintptr_t)&job, b->bs, b->comp,
                   s->ss_h, s->ss_v, HAVE_BIGENDIAN, &admitted));
        if (!admitted) {
            if (!s->td->error_info) {
                s->td->error_info = AVERROR_INVALIDDATA;
                av_log(NULL, AV_LOG_ERROR, "Bitstream not supported, reference frame has invalid dimensions\n");
            }
            return;
        }
    }
    const unsigned w = ff_vp9_bwh_tab[1][b->bs][0], h = ff_vp9_bwh_tab[1][b->bs][1];
    for (unsigned p = 0; p < 3; p++) {
        const uint8_t *eobs = p ? td->uveob[p - 1] : td->eob;
        const size_t n = b->skip ? 0 : (4 * w * h) >> (p ? s->ss_h + s->ss_v : 0);
        av_assert0(vive_vp9_recon_transform_plane(eobs, n, b->mode, sizeof(b->mode),
                   (const uint8_t *)ff_vp9_intra_txfm_type, sizeof(ff_vp9_intra_txfm_type),
                   (uintptr_t)&job, p, w, h, s->cols - td->col, s->rows - td->row, b->tx, b->uvtx,
                   s->ss_h, s->ss_v, b->bs, intra, b->skip, b->uvmode, s->s.h.lossless, bytes,
                   HAVE_BIGENDIAN, sizeof(ff_vp9_intra_txfm_type[0])));
    }
}

void ff_vp9_intra_recon_8bpp(VP9TileData *td, ptrdiff_t yoff, ptrdiff_t uvoff)
{
    vp9_reconstruct_picture(td, yoff, uvoff, 1, 1);
}

void ff_vp9_intra_recon_16bpp(VP9TileData *td, ptrdiff_t yoff, ptrdiff_t uvoff)
{
    vp9_reconstruct_picture(td, yoff, uvoff, 2, 1);
}

void ff_vp9_inter_recon_8bpp(VP9TileData *td)
{
    vp9_reconstruct_picture(td, 0, 0, 1, 0);
}

void ff_vp9_inter_recon_16bpp(VP9TileData *td)
{
    vp9_reconstruct_picture(td, 0, 0, 2, 0);
}
