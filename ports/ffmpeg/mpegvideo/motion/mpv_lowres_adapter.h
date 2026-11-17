/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The one-column MPEG callback uses the same phase rounding, negative
 * strides and overlapping view as the wider H.264 chroma callbacks. */
#define VIVE_MC_CHROMA_SAMPLER_ONLY 1
#define vive_h264_mc_chroma vive_mpv_chroma_samples
#define vive_h264_mc_chroma_shared vive_mpv_chroma_overlapping
#include "mpv_chroma_sampler.h"
#undef vive_h264_mc_chroma
#undef vive_h264_mc_chroma_shared
#undef VIVE_MC_CHROMA_SAMPLER_ONLY

static void put_h264_chroma_mc1(uint8_t *dst, const uint8_t *src, ptrdiff_t stride, int h, int x, int y)
{
    vive_mc_chroma(dst, src, stride, h, x, y, 1, 8, 0);
}

static void avg_h264_chroma_mc1(uint8_t *dst, const uint8_t *src, ptrdiff_t stride, int h, int x, int y)
{
    vive_mc_chroma(dst, src, stride, h, x, y, 1, 8, 1);
}

static void mpv_low_tile(MPVContext *s, uint8_t *dest, const uint8_t *base, const uint64_t tile[5],
                         int stride, int edge_w, int edge_h, int margin, int block, h264_chroma_mc_func op)
{
    int x = (int)av_le2ne64(tile[0]), y = (int)av_le2ne64(tile[1]);
    const uint8_t *src = base + (ptrdiff_t)y * stride + x;
    if (av_le2ne64(tile[4])) {
        s->vdsp.emulated_edge_mc(s->sc.edge_emu_buffer, src, stride, stride, margin, margin, x, y, edge_w, edge_h);
        src = s->sc.edge_emu_buffer;
    }
    op(dest, src, stride, block, av_le2ne64(tile[2]), av_le2ne64(tile[3]));
}

static void mpv_low_four(MPVContext *s, uint8_t *dest[], uint8_t *const refs[], int dir, const h264_chroma_mc_func *op)
{
    const int low = s->avctx->lowres, block = 8 >> low;
    uint64_t jobs[5][5];
    if (!vive_mpv_low_tiles(MV_READ(s->mv), MV_EDIT(jobs), dir, s->mb_x, s->mb_y, low, s->quarter_sample,
                            s->h_edge_pos, s->v_edge_pos, HAVE_BIGENDIAN))
        return;
    for (int i = 0; i < 4; i++) {
        uint8_t *pixels = dest[0] + ((i & 1) + (ptrdiff_t)(i >> 1) * s->linesize) * block;
        mpv_low_tile(s, pixels, refs[0], jobs[i], s->linesize, s->h_edge_pos >> low, s->v_edge_pos >> low,
                     block + 1, block, op[low]);
    }
    if (!CONFIG_GRAY || !(s->avctx->flags & AV_CODEC_FLAG_GRAY))
        for (int p = 1; p <= 2; p++)
            mpv_low_tile(s, dest[p], refs[p], jobs[4], s->uvlinesize, s->h_edge_pos >> (low + 1),
                         s->v_edge_pos >> (low + 1), 9, block, op[low]);
}

static void mpv_low_interpolate(MPVContext *s, uint8_t *dest[], uint8_t *const refs[], int vx, int vy,
                                const uint64_t *j, const h264_chroma_mc_func *op)
{
    const int low = s->avctx->lowres, row = j[2], field = j[3], bottom = j[4], select = j[5];
    uint64_t data[10], edge;
    if (!vive_mpv_low_geometry(MV_EDIT(data), s->mb_x, row, vx, vy, field, bottom, select, j[7], j[9],
                               j[8], low, s->quarter_sample, s->out_format, s->chroma_x_shift, s->chroma_y_shift,
                               s->h_edge_pos, s->v_edge_pos, &edge))
        return;
    for (int k = 0; k < 10; k++) data[k] = av_le2ne64(data[k]);
    const int sx = (int)data[0], sy = (int)data[1], ux = (int)data[2], uy = (int)data[3];
    ptrdiff_t step = s->cur_pic.linesize[0] * (1 << field);
    ptrdiff_t uvstep = s->cur_pic.linesize[1] * (1 << field);
    const uint8_t *src[3] = {refs[0] + sy * step + sx, refs[1] + uy * uvstep + ux, refs[2] + uy * uvstep + ux};
    int color = !CONFIG_GRAY || !(s->avctx->flags & AV_CODEC_FLAG_GRAY);
    if (edge) {
        uint8_t *scratch = s->sc.edge_emu_buffer;
        int w = s->h_edge_pos >> low, h = s->v_edge_pos >> low;
        s->vdsp.emulated_edge_mc(scratch, src[0], s->cur_pic.linesize[0], s->cur_pic.linesize[0],
                                 17, 17 + field, sx, sy * (1 << field), w, h);
        src[0] = scratch;
        if (color) {
            uint8_t *plane = scratch + 18 * s->linesize;
            for (int p = 1; p <= 2; p++) {
                s->vdsp.emulated_edge_mc(plane, src[p], s->cur_pic.linesize[1], s->cur_pic.linesize[1],
                                         9, 9 + field, ux, uy * (1 << field), w >> 1, h >> 1);
                src[p] = plane;
                if (p == 1) plane += (10 - !!(s->workaround_bugs & FF_BUG_IEDGE)) * s->uvlinesize;
            }
        }
    }
    op[low - 1](dest[0] + bottom * s->linesize, src[0] + select * s->linesize,
                step, data[8], data[4], data[5]);
    if (color && data[9])
        for (int p = 1; p <= 2; p++)
            op[low - 1 + s->chroma_x_shift](dest[p] + bottom * s->uvlinesize, src[p] + select * s->uvlinesize,
                                           uvstep, data[9], data[6], data[7]);
}

static void MPV_motion_lowres(MPVContext *s, uint8_t *y, uint8_t *u, uint8_t *v, int dir,
                              uint8_t *const *reference, const h264_chroma_mc_func *pixels)
{
    uint64_t count, jobs[4][11];
    if (!vive_mpv_motion_parts(MV_READ(s->field_select), MV_EDIT(jobs), dir, s->mv_type, 1, 0,
                               s->picture_structure, s->pict_type, s->first_field, 0, 0, 0, 0,
                               s->mb_y, HAVE_BIGENDIAN, &count))
        return;
    int height = 16 >> s->avctx->lowres;
    for (unsigned i = 0; i < count; i++) {
        uint64_t *job = jobs[i];
        for (int j = 0; j < 11; j++) job[j] = av_le2ne64(job[j]);
        uint8_t *dest[] = { y + (ptrdiff_t)job[9] * height * s->linesize,
                            u + (ptrdiff_t)job[9] * (height >> s->chroma_y_shift) * s->uvlinesize,
                            v + (ptrdiff_t)job[9] * (height >> s->chroma_y_shift) * s->uvlinesize };
        uint8_t *const *refs = job[6] ? s->cur_pic.ptr->f->data : reference;
        const h264_chroma_mc_func *op = job[10] ? s->h264chroma.avg_h264_chroma_pixels_tab : pixels;
        if (job[0] == 3)
            mpv_low_four(s, dest, refs, dir, op);
        else
            mpv_low_interpolate(s, dest, refs, s->mv[dir][job[1]][0], s->mv[dir][job[1]][1], job, op);
    }
}
