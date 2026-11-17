/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ff_bitstream_state.h"
#include "libavutil/avassert.h"
#ifdef VIVE_RV40_DECODER_LOCAL
#include VIVE_RV40_DECODER_LOCAL
#else
#include "rv40_decoder.h"
#endif

static uint8_t rv40_cells[23590 * 4], rv40_bases[124 * 4];

static av_cold void rv40_init_tables(void)
{
    uint8_t records[81 * 4];
    uint64_t used;
    av_assert0(vive_rv40_tables(rv40_cells, sizeof(rv40_cells), rv40_bases, sizeof(rv40_bases),
                                records, sizeof(records), HAVE_BIGENDIAN, &used));
}

static inline size_t rv40_bytes(const GetBitContext *gb)
{
    return get_bits_bytesize(gb, 1) + AV_INPUT_BUFFER_PADDING_SIZE;
}

bool ff_vive_rv40_size_check(uint64_t job, uint64_t w, uint64_t h, uint64_t *status)
{
    *status = av_image_check_size(w, h, 0, (AVCodecContext *)(uintptr_t)job);
    return true;
}

static int rv40_parse_slice_header(RV34DecContext *r, GetBitContext *gb, SliceInfo *si)
{
    uint8_t state[24];
    uint64_t error, t, q, table, stamp, w, h, start;
    vive_ff_load_bits(state, gb);
    av_assert0(vive_rv40_slice(gb->buffer, rv40_bytes(gb), state, sizeof(state), (uintptr_t)r->s.avctx,
                               r->s.width, r->s.height, AVERROR_INVALIDDATA, &error, &t, &q, &table,
                               &stamp, &w, &h, &start));
    vive_ff_store_bits(gb, state);
    *si = (SliceInfo){ .type=t, .quant=q, .vlc_set=table, .pts=stamp, .width=w, .height=h, .start=start };
    return (int)error;
}

static int rv40_decode_intra_types(RV34DecContext *r, GetBitContext *gb, int8_t *dst)
{
    uint8_t state[24];
    int stride = r->intra_types_stride;
    vive_ff_load_bits(state, gb);
    av_assert0(vive_rv40_intra(gb->buffer, rv40_bytes(gb), state, sizeof(state), rv40_cells,
                               sizeof(rv40_cells), rv40_bases, sizeof(rv40_bases), (uint8_t *)dst - stride,
                               4 * stride + 4, stride, r->s.first_slice_line, HAVE_BIGENDIAN));
    vive_ff_store_bits(gb, state);
    return 0;
}

static int rv40_decode_mb_info(RV34DecContext *r)
{
    MpegEncContext *s = &r->s;
    GetBitContext *gb = &r->gb;
    uint8_t state[24];
    uint64_t run, kind, escape;
    int p = s->pict_type == AV_PICTURE_TYPE_P;
    vive_ff_load_bits(state, gb);
    av_assert0(vive_rv40_mb(gb->buffer, rv40_bytes(gb), state, sizeof(state), rv40_cells, sizeof(rv40_cells),
                            rv40_bases, sizeof(rv40_bases), (const uint8_t *)r->mb_type,
                            (size_t)s->mb_stride * s->mb_height * sizeof(*r->mb_type),
                            (const uint8_t *)r->avail_cache, sizeof(r->avail_cache),
                            s->mb_x + s->mb_y * s->mb_stride, s->mb_stride, s->mb_num, p,
                            r->mb_skip_run, HAVE_BIGENDIAN, &run, &kind, &escape));
    vive_ff_store_bits(gb, state);
    r->mb_skip_run = (int)run;
    if (escape)
        av_log(s->avctx, AV_LOG_ERROR, p ? "Dquant for P-frame\n" : "Dquant for B-frame\n");
    return (int)kind;
}

typedef struct ViveRV40Row {
    RV34DSPContext *dsp;
    uint8_t *base;
    ptrdiff_t stride;
} ViveRV40Row;

bool ff_vive_rv40_row_strength(uint64_t job, uint64_t at, uint64_t dir, uint64_t beta,
                               uint64_t beta2, uint64_t edge, uint64_t *p, uint64_t *q, uint64_t *strong)
{
    ViveRV40Row *r = (ViveRV40Row *)(uintptr_t)job;
    int left, right;
    *strong = r->dsp->rv40_loop_filter_strength[dir](r->base + (ptrdiff_t)at, r->stride, beta,
                                                      beta2, edge, &left, &right);
    *p = left;
    *q = right;
    return true;
}

bool ff_vive_rv40_row_strong(uint64_t job, uint64_t at, uint64_t dir, uint64_t alpha,
                             uint64_t limit, uint64_t dither, uint64_t chroma)
{
    ViveRV40Row *r = (ViveRV40Row *)(uintptr_t)job;
    r->dsp->rv40_strong_loop_filter[dir](r->base + (ptrdiff_t)at, r->stride, alpha, limit, dither, chroma);
    return true;
}

bool ff_vive_rv40_row_weak(uint64_t job, uint64_t at, uint64_t dir, uint64_t p, uint64_t q, uint64_t alpha,
                           uint64_t beta, uint64_t limit, uint64_t lq, uint64_t lp)
{
    ViveRV40Row *r = (ViveRV40Row *)(uintptr_t)job;
    r->dsp->rv40_weak_loop_filter[dir](r->base + (ptrdiff_t)at, r->stride, p, q, alpha, beta, limit, lq, lp);
    return true;
}

static void rv40_loop_filter(RV34DecContext *r, int row)
{
    MpegEncContext *s = &r->s;
    const int current = row * s->mb_stride, width = s->mb_width;
    const size_t count = (size_t)s->mb_stride * s->mb_height;
    av_assert0(vive_rv40_filter_masks((uint8_t *)(s->cur_pic.mb_type + current), 4 * width,
                                      (uint8_t *)(r->cbp_luma + current), 2 * width,
                                      (uint8_t *)(r->deblock_coefs + current), 2 * width,
                                      r->cbp_chroma + current, width, width, IS_INTRA(~0U),
                                      MB_TYPE_SEPARATE_DC, HAVE_BIGENDIAN));
    for (int c = 0; c < 3; ++c) {
        int side = c ? 8 : 16;
        ptrdiff_t stride = c ? s->uvlinesize : s->linesize;
        const uint8_t *code = c ? r->cbp_chroma : (uint8_t *)r->cbp_luma;
        ViveRV40Row call = { &r->rdsp, s->cur_pic.data[c] + row * side * stride, stride };
        av_assert0(vive_rv40_filter_plane((uintptr_t)&call, code, count * (c ? 1 : 2),
                    (uint8_t *)r->deblock_coefs, 2 * count, (uint8_t *)s->cur_pic.mb_type, 4 * count,
                    (uint8_t *)s->cur_pic.qscale_table, count, row, width, s->mb_height, s->mb_stride,
                    stride, c, (uint64_t)s->width * s->height, IS_INTRA(~0U) | MB_TYPE_SEPARATE_DC,
                    HAVE_BIGENDIAN));
    }
}
