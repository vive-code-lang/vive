/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_RV34_MACROBLOCK_LOCAL
#include VIVE_RV34_MACROBLOCK_LOCAL
#else
#include "rv34_macroblock.h"
#endif

typedef struct RV34Macroblock {
    RV34DecContext *r;
    int8_t *modes;
    int16_t *dc;
} RV34Macroblock;

static RV34Macroblock *rv34_job(uint64_t token) { return (RV34Macroblock *)(uintptr_t)token; }
static size_t mode_span(const RV34Macroblock *j) { return 3 * j->r->intra_types_stride + 4; }

bool ff_vive_rvmb_read_field(uint64_t job, uint64_t bits, uint64_t *value)
{
    GetBitContext *gb = &rv34_job(job)->r->gb;
    *value = bits == 1 ? get_bits1(gb) : get_bits(gb, 2);
    return true;
}

bool ff_vive_rvmb_read_type(uint64_t job, uint64_t *kind)
{
    RV34DecContext *r = rv34_job(job)->r;
    r->block_type = r->decode_mb_info(r);
    *kind = r->block_type;
    return true;
}

bool ff_vive_rvmb_publish_type(uint64_t job, uint64_t kind, uint64_t intra, uint64_t saved, uint64_t large)
{
    RV34DecContext *r = rv34_job(job)->r;
    MpegEncContext *s = &r->s;
    int at = s->mb_x + s->mb_y * s->mb_stride;
    s->cur_pic.mb_type[at] = intra ? (large ? MB_TYPE_INTRA16x16 : MB_TYPE_INTRA) : rv34_mb_type_to_lavc[kind];
    if (!intra) r->mb_type[at] = saved;
    r->is16 = large;
    r->block_type = kind;
    return true;
}

bool ff_vive_rvmb_vectors(uint64_t job, uint64_t kind, uint64_t *ok)
{
    *ok = rv34_decode_mv(rv34_job(job)->r, kind) >= 0;
    return true;
}

bool ff_vive_rvmb_modes(uint64_t job, uint64_t *ok)
{
    RV34Macroblock *j = rv34_job(job);
    *ok = j->r->decode_intra_types(j->r, &j->r->gb, j->modes) >= 0;
    return true;
}

bool ff_vive_rvmb_dquant(uint64_t job)
{
    av_log(rv34_job(job)->r->s.avctx, AV_LOG_ERROR, "Need DQUANT\n");
    return true;
}

bool ff_vive_rvmb_axes(uint64_t job, uint64_t luma, uint64_t chroma)
{
    RV34DecContext *r = rv34_job(job)->r;
    r->luma_vlc = luma;
    r->chroma_vlc = chroma;
    return true;
}

bool ff_vive_rvmb_book(uint64_t job, uint64_t inter)
{
    RV34DecContext *r = rv34_job(job)->r;
    r->cur_vlcs = choose_vlc_set(r->si.quant, r->si.vlc_set, inter);
    return true;
}

bool ff_vive_rvmb_cbp(uint64_t job, uint64_t large, uint64_t *cbp)
{
    RV34DecContext *r = rv34_job(job)->r;
    *cbp = rv34_decode_cbp(&r->gb, r->cur_vlcs, large);
    return true;
}

bool ff_vive_rvmb_neighbors(uint64_t job)
{
    RV34DecContext *r = rv34_job(job)->r;
    MpegEncContext *s = &r->s;
    s->qscale = r->si.quant;
    return vive_rv34_mb_neighbors((const uint8_t *)s->cur_pic.mb_type, sizeof(uint32_t) * s->mb_stride * s->mb_height,
                                  (uint8_t *)r->avail_cache, sizeof(r->avail_cache), s->mb_x, s->mb_y,
                                  s->mb_width, s->mb_stride, s->resync_mb_x, s->resync_mb_y, HAVE_BIGENDIAN);
}

bool ff_vive_rvmb_header(uint64_t job, uint64_t intra, uint64_t *cbp)
{
    RV34Macroblock *j = rv34_job(job);
    return vive_rv34_mb_header(job, (uint8_t *)j->modes, mode_span(j), j->r->intra_types_stride,
                               intra, j->r->rv30, j->r->s.pict_type, cbp);
}

bool ff_vive_rvmb_edge_mask(uint64_t job, uint64_t *mask)
{
    RV34DecContext *r = rv34_job(job)->r;
    MpegEncContext *s = &r->s;
    int origin = s->mb_x * 2 + s->mb_y * 2 * s->b8_stride;
    /* MPV motion_val points four two-component vectors into its allocation. */
    return vive_rv34_mb_edges((const uint8_t *)(s->cur_pic.motion_val[0] - 4),
               4 * (size_t)(origin + s->b8_stride + 6), (uint8_t *)r->deblock_coefs,
               sizeof(*r->deblock_coefs) * s->mb_stride * s->mb_height, origin + 4, s->mb_x,
               s->mb_y, s->b8_stride, s->mb_stride, s->first_slice_line, r->rv30, HAVE_BIGENDIAN, mask);
}

bool ff_vive_rvmb_record(uint64_t job, uint64_t cbp, uint64_t mask, uint64_t *intra)
{
    RV34DecContext *r = rv34_job(job)->r;
    MpegEncContext *s = &r->s;
    unsigned at = s->mb_x + s->mb_y * s->mb_stride;
    r->cbp_luma[at] = cbp;
    r->cbp_chroma[at] = cbp >> 16;
    r->deblock_coefs[at] = mask;
    s->cur_pic.qscale_table[at] = s->qscale;
    *intra = !!IS_INTRA(s->cur_pic.mb_type[at]);
    return true;
}

bool ff_vive_rvmb_reconstruct(uint64_t job, uint64_t cbp, uint64_t intra)
{
    RV34Macroblock *j = rv34_job(job);
    RV34DecContext *r = j->r;
    int q = r->s.qscale, dc = (intra ? r->luma_dc_quant_i : r->luma_dc_quant_p)[q];
    return vive_rv34_reconstruct(job, (const uint8_t *)j->modes, mode_span(j),
               (uint8_t *)r->avail_cache, sizeof(r->avail_cache), r->intra_types_stride, q, dc,
               cbp, r->luma_vlc, r->chroma_vlc, intra, r->is16, HAVE_BIGENDIAN);
}

bool ff_vive_rvmb_coefficients(uint64_t job, uint64_t grouped, uint64_t fc, uint64_t sc,
                               uint64_t dc, uint64_t ac1, uint64_t ac2, uint64_t *nonzero)
{
    RV34Macroblock *j = rv34_job(job);
    RV34DecContext *r = j->r;
    *nonzero = rv34_decode_block(grouped ? j->dc : r->block, &r->gb, r->cur_vlcs, fc, sc, dc, ac1, ac2);
    return true;
}

bool ff_vive_rvmb_inverse(uint64_t job, uint64_t ac)
{
    RV34Macroblock *j = rv34_job(job);
    (ac ? j->r->rdsp.rv34_inv_transform : j->r->rdsp.rv34_inv_transform_dc)(j->dc);
    return true;
}

bool ff_vive_rvmb_grouped_dc(uint64_t job, uint64_t index, uint64_t *dc)
{
    *dc = rv34_job(job)->dc[index];
    return true;
}

bool ff_vive_rvmb_block_dc(uint64_t job, uint64_t *dc)
{
    *dc = rv34_job(job)->r->block[0];
    return true;
}

bool ff_vive_rvmb_set_dc(uint64_t job, uint64_t dc)
{
    rv34_job(job)->r->block[0] = dc;
    return true;
}

static uint8_t *rv34_destination(RV34DecContext *r, int plane, int index, ptrdiff_t *stride)
{
    int cols = plane ? 2 : 4;
    *stride = plane ? r->s.uvlinesize : r->s.linesize;
    return r->s.dest[plane] + 4 * (index % cols + index / cols * *stride);
}

bool ff_vive_rvmb_full_add(uint64_t job, uint64_t plane, uint64_t index)
{
    RV34DecContext *r = rv34_job(job)->r;
    ptrdiff_t stride;
    uint8_t *dst = rv34_destination(r, plane, index, &stride);
    r->rdsp.rv34_idct_add(dst, stride, r->block);
    return true;
}

bool ff_vive_rvmb_dc_add(uint64_t job, uint64_t plane, uint64_t index, uint64_t dc)
{
    RV34DecContext *r = rv34_job(job)->r;
    ptrdiff_t stride;
    uint8_t *dst = rv34_destination(r, plane, index, &stride);
    r->rdsp.rv34_idct_dc_add(dst, stride, (int)dc);
    return true;
}

bool ff_vive_rvmb_predict(uint64_t job, uint64_t plane, uint64_t index, uint64_t small,
                          uint64_t mode, uint64_t repeat_corner)
{
    RV34DecContext *r = rv34_job(job)->r;
    ptrdiff_t stride;
    uint8_t *dst = rv34_destination(r, plane, index, &stride);
    if (small) {
        uint32_t edge;
        const uint8_t *top = dst - stride + 4;
        if (repeat_corner) {
            edge = dst[3 - stride] * UINT32_C(0x01010101);
            top = (const uint8_t *)&edge;
        }
        r->h.pred4x4[mode](dst, top, stride);
    } else if (plane) {
        r->h.pred8x8[mode](dst, stride);
    } else {
        r->h.pred16x16[mode](dst, stride);
    }
    return true;
}

static int rv34_checked_macroblock(RV34DecContext *r, int8_t *modes, int intra)
{
    LOCAL_ALIGNED_16(int16_t, dc, [16]);
    memset(dc, 0, 16 * sizeof(*dc));
    RV34Macroblock j = { r, modes, dc };
    uint64_t result;
    av_assert0(vive_rv34_macroblock((uintptr_t)&j, intra, &result));
    return (int)result;
}

static int rv34_decode_inter_macroblock(RV34DecContext *r, int8_t *modes)
{ return rv34_checked_macroblock(r, modes, 0); }

static int rv34_decode_intra_macroblock(RV34DecContext *r, int8_t *modes)
{ return rv34_checked_macroblock(r, modes, 1); }
