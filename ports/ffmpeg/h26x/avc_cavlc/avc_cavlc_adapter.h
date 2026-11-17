/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <h26x_bit_context.h>
#include <vive_avc_cavlc_mb.h>

typedef struct FFCavlcMacroblock {
    const H264Context *h;
    H264SliceContext *sl;
} FFCavlcMacroblock;

static inline FFCavlcMacroblock *cavlc_mb(uint64_t job)
{
    return (FFCavlcMacroblock *)(uintptr_t)job;
}

static int ff_vive_cavlc_intra(const H264Context *, H264SliceContext *, unsigned *, int);
static int ff_vive_cavlc_inter(const H264Context *, H264SliceContext *, int, unsigned *, int *);
static int ff_vive_cavlc_residual(const H264Context *, H264SliceContext *, unsigned, unsigned, int);

static int ff_vive_cavlc_decode(const H264Context *h, H264SliceContext *sl)
{
    FFCavlcMacroblock job = { h, sl };
    FFViveH26xBits input = ff_vive_h26x_bits(&sl->gb);
    uint64_t status;
    if (!vive_avc_cavlc_decode(input.data, input.bytes, (uintptr_t)&job, input.pos,
                               input.end, input.limit, (uint32_t)AVERROR_INVALIDDATA,
                               sl->mb_x, sl->mb_y, h->mb_stride, h->mb_num,
                               sl->slice_type_nos, sl->slice_type, FRAME_MBAFF(h),
                               (uint32_t)sl->mb_skip_run, MB_FIELD(sl),
                               h->ps.sps->chroma_format_idc, h->ps.sps->bit_depth_luma,
                               h->ps.pps->transform_8x8_mode, &status))
        return AVERROR_INVALIDDATA;
    return (int32_t)status;
}

bool ff_vive_cavlc_mb_position(uint64_t job, uint64_t address)
{
    FFCavlcMacroblock *m = cavlc_mb(job);
    m->sl->mb_xy = address;
    ff_tlog(m->h->avctx, "pic:%d mb:%d/%d\n", m->h->poc.frame_num, m->sl->mb_x, m->sl->mb_y);
    return true;
}

bool ff_vive_cavlc_mb_skip_counter(uint64_t job, uint64_t run)
{
    cavlc_mb(job)->sl->mb_skip_run = (int32_t)run;
    return true;
}

bool ff_vive_cavlc_mb_field(uint64_t job, uint64_t field)
{
    H264SliceContext *sl = cavlc_mb(job)->sl;
    sl->mb_mbaff = sl->mb_field_decoding_flag = field;
    return true;
}

bool ff_vive_cavlc_mb_skipped(uint64_t job, uint64_t pos)
{
    FFCavlcMacroblock *m = cavlc_mb(job);
    ff_vive_h26x_at(&m->sl->gb, pos);
    decode_mb_skip(m->h, m->sl);
    return true;
}

bool ff_vive_cavlc_mb_clear_skip(uint64_t job)
{
    cavlc_mb(job)->sl->prev_mb_skipped = 0;
    return true;
}

bool ff_vive_cavlc_mb_mode(uint64_t job, uint64_t mode)
{
    cavlc_mb(job)->sl->intra16x16_pred_mode = (int32_t)mode;
    return true;
}

bool ff_vive_cavlc_mb_mark_slice(uint64_t job)
{
    FFCavlcMacroblock *m = cavlc_mb(job);
    m->h->slice_table[m->sl->mb_xy] = m->sl->slice_num;
    return true;
}

bool ff_vive_cavlc_mb_pcm_start(uint64_t job, uint64_t pos)
{
    H264SliceContext *sl = cavlc_mb(job)->sl;
    sl->intra_pcm_ptr = sl->gb.buffer + (pos >> 3);
    return true;
}

bool ff_vive_cavlc_mb_pcm_done(uint64_t job, uint64_t flags)
{
    FFCavlcMacroblock *m = cavlc_mb(job);
    int xy = m->sl->mb_xy;
    m->h->cur_pic.qscale_table[xy] = 0;
    memset(m->h->non_zero_count[xy], 16, 48);
    m->h->cur_pic.mb_type[xy] = flags;
    return true;
}

bool ff_vive_cavlc_mb_neighbors(uint64_t job, uint64_t flags)
{
    FFCavlcMacroblock *m = cavlc_mb(job);
    fill_decode_neighbors(m->h, m->sl, flags);
    return true;
}

bool ff_vive_cavlc_mb_caches(uint64_t job, uint64_t flags)
{
    FFCavlcMacroblock *m = cavlc_mb(job);
    fill_decode_caches(m->h, m->sl, flags);
    return true;
}

bool ff_vive_cavlc_mb_invalid_skip(uint64_t job, uint64_t run)
{
    av_log(cavlc_mb(job)->h->avctx, AV_LOG_ERROR, "mb_skip_run %d is invalid\n", (int32_t)run);
    return true;
}

bool ff_vive_cavlc_mb_invalid_type(uint64_t job, uint64_t code)
{
    FFCavlcMacroblock *m = cavlc_mb(job);
    av_log(m->h->avctx, AV_LOG_ERROR, "mb_type %d in %c slice too large at %d %d\n",
           (int32_t)code, av_get_picture_type_char(m->sl->slice_type), m->sl->mb_x, m->sl->mb_y);
    return true;
}

bool ff_vive_cavlc_mb_missing_pcm(uint64_t job)
{
    av_log(cavlc_mb(job)->h->avctx, AV_LOG_ERROR, "Not enough data for an intra PCM block.\n");
    return true;
}

bool ff_vive_cavlc_mb_cursor(uint64_t job, uint64_t pos)
{
    ff_vive_h26x_at(&cavlc_mb(job)->sl->gb, pos);
    return true;
}

bool ff_vive_cavlc_mb_intra(uint64_t job, uint64_t flags, uint64_t dct,
                            uint64_t *status, uint64_t *updated)
{
    FFCavlcMacroblock *m = cavlc_mb(job);
    unsigned type = flags;
    *status = (uint32_t)ff_vive_cavlc_intra(m->h, m->sl, &type, dct);
    *updated = type;
    return true;
}

bool ff_vive_cavlc_mb_inter(uint64_t job, uint64_t parts, uint64_t flags,
                            uint64_t dct, uint64_t *status, uint64_t *updated, uint64_t *allowed)
{
    FFCavlcMacroblock *m = cavlc_mb(job);
    unsigned type = flags;
    int transform = dct;
    *status = (uint32_t)ff_vive_cavlc_inter(m->h, m->sl, parts, &type, &transform);
    *updated = type;
    *allowed = transform;
    return true;
}

bool ff_vive_cavlc_mb_motion(uint64_t job, uint64_t flags)
{
    FFCavlcMacroblock *m = cavlc_mb(job);
    write_back_motion(m->h, m->sl, flags);
    return true;
}

bool ff_vive_cavlc_mb_residual(uint64_t job, uint64_t flags, uint64_t pattern,
                               uint64_t dct, uint64_t *status)
{
    FFCavlcMacroblock *m = cavlc_mb(job);
    *status = (uint32_t)ff_vive_cavlc_residual(m->h, m->sl, flags, pattern, dct);
    return true;
}
