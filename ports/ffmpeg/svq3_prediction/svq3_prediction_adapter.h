/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_SVQ3_PREDICTION_LOCAL
#include VIVE_SVQ3_PREDICTION_LOCAL
#else
#include "svq3_prediction.h"
#endif
#include "state.h"

bool ff_vive_svq3_next_mv(uint64_t job, uint64_t at, uint64_t *x, uint64_t *y)
{
    const SVQ3Context *s = (const SVQ3Context *)(uintptr_t)job;
    *x = s->next_pic->motion_val[0][at][0];
    *y = s->next_pic->motion_val[0][at][1];
    return true;
}

bool ff_vive_svq3_put_mv(uint64_t job, uint64_t dir, uint64_t at, uint64_t x, uint64_t y)
{
    SVQ3Context *s = (SVQ3Context *)(uintptr_t)job;
    s->cur_pic->motion_val[dir][at][0] = x;
    s->cur_pic->motion_val[dir][at][1] = y;
    return true;
}

bool ff_vive_svq3_predict_plane(uint64_t job, uint64_t dir, uint64_t avg, uint64_t third, uint64_t phase,
                                uint64_t plane, uint64_t block, uint64_t w, uint64_t h, uint64_t x, uint64_t y,
                                uint64_t sx, uint64_t sy, uint64_t edge, uint64_t fw, uint64_t fh)
{
    SVQ3Context *s = (SVQ3Context *)(uintptr_t)job;
    const AVFrame *ref = (dir ? s->next_pic : s->last_pic)->f;
    const int pitch = s->cur_pic->f->linesize[!!plane];
    uint8_t *dst = s->cur_pic->f->data[plane] + x + y * pitch;
    const uint8_t *src = ref->data[plane] + (int64_t)sx + (int64_t)sy * pitch;
    if (edge) {
        s->vdsp.emulated_edge_mc(s->edge_emu_buffer, src, pitch, pitch, w + 1, h + 1, sx, sy, fw, fh);
        src = s->edge_emu_buffer;
    }
    if (third) {
        tpel_mc_func op = (avg ? s->tdsp.avg_tpel_pixels_tab : s->tdsp.put_tpel_pixels_tab)[phase];
        op(dst, src, pitch, w, h);
    } else {
        op_pixels_func op = (avg ? s->hdsp.avg_pixels_tab : s->hdsp.put_pixels_tab)[block][phase];
        op(dst, src, pitch, h);
    }
    return true;
}

static void svq3_mc_dir_part(SVQ3Context *s, int x, int y, int w, int h, int mx, int my,
                             int phase, int third, int dir, int avg)
{
    av_assert0(vive_svq3_project((uintptr_t)s, dir, avg, third, phase, w, h, x, y, mx, my,
                                 s->h_edge_pos, s->v_edge_pos, !!(s->avctx->flags & AV_CODEC_FLAG_GRAY)));
}

static int svq3_mc_dir(SVQ3Context *s, int size, int mode, int dir, int avg)
{
    GetBitContext *gb = &s->gb_slice;
    uint8_t state[24] = { 0 };
    uint64_t bad;
    vive_ff_load_bits(state, gb);
    av_assert0(vive_svq3_motion((uintptr_t)s, gb->buffer, (gb->size_in_bits + 7u) / 8 + AV_INPUT_BUFFER_PADDING_SIZE,
                                (const uint8_t *)s->ref_cache[dir], sizeof(s->ref_cache[dir]), state, sizeof(state),
                                (uint8_t *)s->mv_cache[dir], sizeof(s->mv_cache[dir]), size, mode, dir, avg,
                                s->mb_x, s->mb_y, s->b_stride, s->h_edge_pos, s->v_edge_pos, s->frame_num_offset,
                                s->prev_frame_num_offset, !!(s->avctx->flags & AV_CODEC_FLAG_GRAY), HAVE_BIGENDIAN, &bad));
    vive_ff_store_bits(gb, state);
    if (bad) av_log(s->avctx, AV_LOG_ERROR, "invalid MV vlc\n");
    return bad ? -1 : 0;
}

typedef struct SVQ3BlockPlanes {
    SVQ3Context *s;
    uint8_t *data[3];
    int pitch[3];
} SVQ3BlockPlanes;

bool ff_vive_svq3_prefetch(uint64_t job, uint64_t mbx)
{
    SVQ3BlockPlanes *p = (SVQ3BlockPlanes *)(uintptr_t)job;
    p->s->vdsp.prefetch(p->data[0] + (mbx & 3) * 4 * p->pitch[0] + 64, p->pitch[0], 4);
    p->s->vdsp.prefetch(p->data[1] + (mbx & 7) * p->pitch[1] + 64, p->data[2] - p->data[1], 2);
    return true;
}

bool ff_vive_svq3_predict_block(uint64_t job, uint64_t plane, uint64_t index, uint64_t side,
                                uint64_t mode, uint64_t top_right)
{
    SVQ3BlockPlanes *p = (SVQ3BlockPlanes *)(uintptr_t)job;
    uint8_t *dst = p->data[plane];
    int pitch = p->pitch[plane];
    if (side == 4) {
        dst += p->s->block_offset[index];
        p->s->hpc.pred4x4[mode](dst, top_right ? dst + 4 - pitch : NULL, pitch);
    } else if (side == 8) {
        p->s->hpc.pred8x8[mode](dst, pitch);
    } else {
        p->s->hpc.pred16x16[mode](dst, pitch);
    }
    return true;
}

bool ff_vive_svq3_residual_add(uint64_t job, uint8_t *coeffs, size_t count, uint64_t plane, uint64_t index,
                               uint64_t qp, uint64_t dc)
{
    SVQ3BlockPlanes *p = (SVQ3BlockPlanes *)(uintptr_t)job;
    svq3_add_idct_c(p->data[plane] + p->s->block_offset[index], (int16_t *)coeffs + 16 * index,
                    p->pitch[plane], qp, dc);
    return true;
}

bool ff_vive_svq3_residual_luma_dc(uint64_t job, uint8_t *coeffs, size_t count, uint64_t qp)
{
    SVQ3BlockPlanes *p = (SVQ3BlockPlanes *)(uintptr_t)job;
    svq3_luma_dc_dequant_idct_c((int16_t *)coeffs, p->s->mb_luma_dc[0], qp);
    return true;
}

bool ff_vive_svq3_residual_chroma_dc(uint64_t job, uint8_t *coeffs, size_t count, uint64_t plane)
{
    SVQ3BlockPlanes *p = (SVQ3BlockPlanes *)(uintptr_t)job;
    p->s->h264dsp.chroma_dc_dequant_idct((int16_t *)coeffs + 256 * plane, p->s->dequant4_coeff[4][0]);
    return true;
}

static void hl_decode_mb(SVQ3Context *s)
{
    SVQ3BlockPlanes p = { .s = s };
    const unsigned type = s->cur_pic->mb_type[s->mb_xy];
    for (unsigned i = 0; i < 3; ++i) {
        p.pitch[i] = s->cur_pic->f->linesize[!!i];
        p.data[i] = s->cur_pic->f->data[i] + (s->mb_x + s->mb_y * (ptrdiff_t)p.pitch[i]) * (i ? 8 : 16);
    }
    av_assert0(vive_svq3_reconstruct((uintptr_t)&p, scan8, sizeof(scan8), s->non_zero_count_cache,
                                     sizeof(s->non_zero_count_cache), (const uint8_t *)s->intra4x4_pred_mode_cache,
                                     sizeof(s->intra4x4_pred_mode_cache), (uint8_t *)s->mb, sizeof(s->mb), s->mb_x,
                                     !!IS_INTRA(type), !!IS_INTRA4x4(type), s->chroma_pred_mode, s->intra16x16_pred_mode,
                                     s->cbp, s->qscale, ff_h264_chroma_qp[0][s->qscale + 12] - 12, HAVE_BIGENDIAN));
}
