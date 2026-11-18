/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_MPV_MOTION_LOCAL
#include VIVE_MPV_MOTION_LOCAL
#else
#include "vive_mpv_motion.h"
#endif
#include "libavutil/bswap.h"
#define MV_READ(a) (const uint8_t *)(a), sizeof(a)
#define MV_EDIT(a) (uint8_t *)(a), sizeof(a)

#ifdef VIVE_MPV_LOWRES_ONLY
#include "mpv_lowres_adapter.h"
#else
static const uint8_t *mpv_edge(MPVContext *s, uint8_t *buffer, const uint8_t *source, int stride,
                               int w, int h, int x, int y, int edge_w, int edge_h)
{
    s->vdsp.emulated_edge_mc(buffer, source, stride, stride, w, h, x, y, edge_w, edge_h);
    return buffer;
}

static void mpv_interpolate(MPVContext *s, uint8_t *dest[], uint8_t *const refs[],
                            const op_pixels_func (*pix)[4], const qpel_mc_func (*qp)[16],
                            int vx, int vy, int row, int field, int bottom, int select, int half,
                            int h, int quarter)
{
    int reject = (!CONFIG_SMALL && s->out_format == FMT_MPEG1) ||
                 (CONFIG_SMALL && (s->codec_id == AV_CODEC_ID_MPEG1VIDEO || s->codec_id == AV_CODEC_ID_MPEG2VIDEO));
    uint64_t data[6], edge;
    if (!vive_mpv_motion_geometry(MV_EDIT(data), s->mb_x, row, vx, vy, field, half, h, quarter, s->out_format,
                                  s->chroma_x_shift, s->chroma_y_shift, s->workaround_bugs,
                                  s->h_edge_pos, s->v_edge_pos, reject, &edge))
        return;
    int x = (int)av_le2ne64(data[0]), y = (int)av_le2ne64(data[1]);
    int ux = (int)av_le2ne64(data[2]), uy = (int)av_le2ne64(data[3]);
    unsigned yp = av_le2ne64(data[4]), up = av_le2ne64(data[5]);
    if (edge == 2) {
        av_log(s->avctx, AV_LOG_DEBUG, "MPEG motion vector out of boundary (%d %d)\n", x, y);
        return;
    }
    ptrdiff_t stride = (quarter ? s->linesize : s->cur_pic.linesize[0]) * (1 << field);
    ptrdiff_t chroma = (quarter ? s->uvlinesize : s->cur_pic.linesize[1]) * (1 << field);
    const uint8_t *src[3] = {refs[0] + y * stride + x, refs[1] + uy * chroma + ux, refs[2] + uy * chroma + ux};
    int color = !CONFIG_GRAY || !(s->avctx->flags & AV_CODEC_FLAG_GRAY);
    if (edge) {
        uint8_t *scratch = s->sc.edge_emu_buffer;
        src[0] = mpv_edge(s, scratch, src[0], s->linesize, 17, 17 + field, x, y * (1 << field), s->h_edge_pos, s->v_edge_pos);
        if (color) {
            uint8_t *u = scratch + 18 * s->linesize;
            uint8_t *v = u + (10 - !!(s->workaround_bugs & FF_BUG_IEDGE)) * s->uvlinesize;
            src[1] = mpv_edge(s, u, src[1], s->uvlinesize, 9, 9 + field, ux, uy * (1 << field), s->h_edge_pos >> 1, s->v_edge_pos >> 1);
            src[2] = mpv_edge(s, v, src[2], s->uvlinesize, 9, 9 + field, ux, uy * (1 << field), s->h_edge_pos >> 1, s->v_edge_pos >> 1);
        }
    }
    uint8_t *dy = dest[0] + bottom * s->linesize;
    src[0] += select * s->linesize;
    if (quarter) {
        qp[field][yp](dy, src[0], stride);
        if (field) qp[1][yp](dy + 8, src[0] + 8, stride);
    } else {
        pix[0][yp](dy, src[0], stride, h);
    }
    if (color) {
        int group = quarter ? 1 : s->chroma_x_shift, rows = h >> (quarter ? 1 : s->chroma_y_shift);
        for (int j = 0; j < 2; j++) {
            int plane = quarter ? 2 - j : j + 1;
            pix[group][up](dest[plane] + bottom * s->uvlinesize, src[plane] + select * s->uvlinesize, chroma, rows);
        }
    }
    if (!quarter && (CONFIG_H261_ENCODER || CONFIG_H261_DECODER) && s->out_format == FMT_H261)
        ff_h261_loop_filter(s);
}

static void mpv_apply_tile(MPVContext *s, uint8_t *dst, const uint8_t *plane, int x, int y,
                           unsigned phase, int edge, int quarter,
                           const op_pixels_func half[4], const qpel_mc_func qpel[16])
{
    ptrdiff_t stride = s->linesize;
    const uint8_t *src = plane + y * stride + x;
    if (edge)
        src = mpv_edge(s, s->sc.edge_emu_buffer, src, stride, 9, 9, x, y, s->h_edge_pos, s->v_edge_pos);
    if (quarter) qpel[phase](dst, src, stride);
    else         half[phase](dst, src, stride, 8);
}

static void mpv_chroma_tiles(MPVContext *s, uint8_t *dest[], uint8_t *const refs[], const op_pixels_func pix[4], int vx, int vy)
{
    uint64_t sx, sy, phase, edge;
    vive_mpv_chroma_four(s->mb_x, s->mb_y, vx, vy, s->width, s->height,
                         s->h_edge_pos, s->v_edge_pos, &sx, &sy, &phase, &edge);
    const int x = (int)sx, y = (int)sy;
    for (int p = 1; p <= 2; p++) {
        const uint8_t *src = refs[p] + (ptrdiff_t)y * s->uvlinesize + x;
        if (edge)
            src = mpv_edge(s, s->sc.edge_emu_buffer, src, s->uvlinesize, 9, 9, x, y, s->h_edge_pos >> 1, s->v_edge_pos >> 1);
        pix[phase](dest[p], src, s->uvlinesize, 8);
    }
}

static void mpv_four_tiles(MPVContext *s, uint8_t *dest[], int dir, uint8_t *const refs[],
                           const op_pixels_func pix[4], const qpel_mc_func qpel[16])
{
    uint64_t tiles[4][5], mx, my;
    vive_mpv_eight_tiles(MV_READ(s->mv), MV_EDIT(tiles), dir, !!s->quarter_sample, s->mb_x, s->mb_y,
                         s->width, s->height, s->h_edge_pos, s->v_edge_pos, s->linesize, HAVE_BIGENDIAN, &mx, &my);
    for (int i = 0; i < 4; i++) {
        const uint64_t *at = tiles[i];
        mpv_apply_tile(s, dest[0] + (ptrdiff_t)av_le2ne64(at[4]), refs[0], (int)av_le2ne64(at[0]),
                       (int)av_le2ne64(at[1]), av_le2ne64(at[2]), av_le2ne64(at[3]), s->quarter_sample, pix, qpel);
    }
    if (!CONFIG_GRAY || !(s->avctx->flags & AV_CODEC_FLAG_GRAY))
        mpv_chroma_tiles(s, dest, refs, pix, (int)mx, (int)my);
}

static void mpv_overlapped(MPVContext *s, uint8_t *dest[], uint8_t *const refs[], const op_pixels_func pix[4])
{
    uint64_t mx, my;
    struct { int16_t vector[4][5][2]; uint8_t use[4]; } neighbors;
    const size_t mb_cells = (size_t)s->mb_stride * s->mb_height;
    const size_t b8_cells = (size_t)s->b8_stride * (2 * s->mb_height);
    if (!vive_mpv_obmc_cache((const uint8_t *)s->cur_pic.mb_type, mb_cells * sizeof(*s->cur_pic.mb_type),
                             (const uint8_t *)s->cur_pic.motion_val[0], b8_cells * sizeof(*s->cur_pic.motion_val[0]),
                             (uint8_t *)&neighbors, sizeof(neighbors), s->mb_x, s->mb_y, s->mb_width, s->mb_stride, s->b8_stride,
                             HAVE_BIGENDIAN, &mx, &my))
        return;
    ptrdiff_t stride = s->linesize, first = stride < 0 ? -7 * stride : 0;
    size_t span = 7 * FFABS(stride) + 8;
    for (int i = 0; i < 4; i++) {
        int dx = (i & 1) * 8, dy = (i >> 1) * 8;
        uint8_t *pred[5];
        for (int j = 0; j < 5; j++) {
            if (!(neighbors.use[i] & (1 << j))) {
                pred[j] = pred[0];
                continue;
            }
            pred[j] = s->sc.obmc_scratchpad + 8 * (j & 1) + 8 * (j >> 1) * stride;
            uint64_t sx, sy, phase, edge;
            vive_mpv_eight_pel(s->mb_x * 16 + dx, s->mb_y * 16 + dy, neighbors.vector[i][j][0], neighbors.vector[i][j][1],
                               s->width, s->height, s->h_edge_pos, s->v_edge_pos, 1, &sx, &sy, &phase, &edge);
            mpv_apply_tile(s, pred[j], refs[0], (int)sx, (int)sy, phase, edge, 0, pix, NULL);
        }
        vive_mpv_obmc_blend(dest[0] + dx + dy * stride - first, span, pred[0] - first, span, pred[1] - first, span,
                            pred[2] - first, span, pred[3] - first, span, pred[4] - first, span, first, stride);
    }
    if (!CONFIG_GRAY || !(s->avctx->flags & AV_CODEC_FLAG_GRAY))
        mpv_chroma_tiles(s, dest, refs, pix, (int)mx, (int)my);
}

void ff_mpv_motion(MPVContext *s, uint8_t *dest_y, uint8_t *dest_cb, uint8_t *dest_cr, int dir,
                   uint8_t *const *reference, const op_pixels_func (*pixels)[4], const qpel_mc_func (*quarters)[16])
{
    uint64_t luma, chroma, count, jobs[4][11];
    vive_mpv_prefetch(s->mv[dir][0][0], s->mv[dir][0][1], s->mb_x, s->mb_y, s->linesize, s->uvlinesize,
                      !!s->quarter_sample, &luma, &chroma);
    s->vdsp.prefetch(reference[0] + (ptrdiff_t)luma, s->linesize, 4);
    s->vdsp.prefetch(reference[1] + (ptrdiff_t)chroma, reference[2] - reference[1], 2);
    if (!vive_mpv_motion_parts(MV_READ(s->field_select), MV_EDIT(jobs), dir, s->mv_type, CONFIG_SMALL,
                               s->out_format == FMT_MPEG1, s->picture_structure, s->pict_type, s->first_field,
                               s->quarter_sample, s->obmc, CONFIG_MPEG4_DECODER && s->mcsel,
                               CONFIG_WMV2_DECODER && s->mspel && s->codec_id == AV_CODEC_ID_WMV2,
                               s->mb_y, HAVE_BIGENDIAN, &count))
        return;
    for (unsigned j = 0; j < count; j++) {
        uint64_t *p = jobs[j];
        for (int k = 0; k < 11; k++) p[k] = av_le2ne64(p[k]);
        const int *mv = s->mv[dir][p[1]];
        const op_pixels_func (*pix)[4] = p[10] ? s->hdsp.avg_pixels_tab : pixels;
        uint8_t *const *refs = p[6] ? s->cur_pic.ptr->f->data : reference;
        uint8_t *dst[] = { dest_y + (ptrdiff_t)p[9] * 16 * s->linesize,
                           dest_cb + (ptrdiff_t)p[9] * (16 >> s->chroma_y_shift) * s->uvlinesize,
                           dest_cr + (ptrdiff_t)p[9] * (16 >> s->chroma_y_shift) * s->uvlinesize };
        switch (p[0]) {
        case 1:
        case 2: mpv_interpolate(s, dst, refs, pix, quarters, mv[0], mv[1], p[2], p[3], p[4], p[5], p[7], p[8], p[0] == 2); break;
        case 3: mpv_four_tiles(s, dst, dir, refs, pix[1], quarters[1]); break;
        case 4: mpv_overlapped(s, dst, refs, pix[1]); break;
#if CONFIG_MPEG4_DECODER
        case 5: ff_mpeg4_mcsel_motion(s, dst[0], dst[1], dst[2], refs); break;
#endif
#if CONFIG_WMV2_DECODER
        case 6: ff_mspel_motion(s, dst[0], dst[1], dst[2], refs, pix, mv[0], mv[1], 16); break;
#endif
        }
    }
}
#endif
#undef MV_READ
#undef MV_EDIT
