/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "bit_context.h"
#ifdef VIVE_AVC_CAVLC_RESIDUAL_LOCAL
#include VIVE_AVC_CAVLC_RESIDUAL_LOCAL
#else
#include "vive_cavlc_residual.h"
#endif

typedef struct AVCResidualPlane {
    const H264Context *h;
    H264SliceContext *sl;
    const uint8_t *scan4, *scan8;
} AVCResidualPlane;

static inline AVCResidualPlane *cavlc_job(uint64_t job)
{
    return (AVCResidualPlane *)(uintptr_t)job;
}

/* Both coefficient implementations have the same block contract. The
 * checked entropy reader additionally accepts the size of its write view. */
#define CAVLC_COEFF_ARGS const H264Context *, H264SliceContext *, GetBitContext *, \
                         int16_t *, int, const uint8_t *, const uint32_t *, int
typedef int FFCavlcCoefficients(CAVLC_COEFF_ARGS);
typedef int FFCavlcSizedCoefficients(CAVLC_COEFF_ARGS, int);
#undef CAVLC_COEFF_ARGS

static inline int cavlc_native_coefficients(FFCavlcCoefficients *read, AVCResidualPlane *j,
        int16_t *block, int index, const uint8_t *scan, const uint32_t *quant, int count, int capacity)
{
    return read(j->h, j->sl, &j->sl->gb, block, index, scan, quant, count);
}

static inline int cavlc_sized_coefficients(FFCavlcSizedCoefficients *read, AVCResidualPlane *j,
        int16_t *block, int index, const uint8_t *scan, const uint32_t *quant, int count, int capacity)
{
    return read(j->h, j->sl, &j->sl->gb, block, index, scan, quant, count, capacity);
}

#define CAVLC_READ(...) _Generic(&decode_residual,                     \
    FFCavlcCoefficients *: cavlc_native_coefficients,                 \
    FFCavlcSizedCoefficients *: cavlc_sized_coefficients)(&decode_residual, __VA_ARGS__)

bool ff_vive_cavlcr_mode(uint64_t job, uint64_t cursor, uint64_t pattern, uint64_t mode)
{
    AVCResidualPlane *j = cavlc_job(job);
    ff_vive_h26x_at(&j->sl->gb, cursor);
    j->h->cbp_table[j->sl->mb_xy] = j->sl->cbp = pattern;
    j->h->cur_pic.mb_type[j->sl->mb_xy] = mode;
    return true;
}

bool ff_vive_cavlcr_pattern_error(uint64_t job, uint64_t cursor, uint64_t code)
{
    AVCResidualPlane *j = cavlc_job(job);
    ff_vive_h26x_at(&j->sl->gb, cursor);
    av_log(j->h->avctx, AV_LOG_ERROR, "cbp too large (%u) at %d %d\n",
           (unsigned)code, j->sl->mb_x, j->sl->mb_y);
    return true;
}

bool ff_vive_cavlcr_gray(uint64_t job)
{
    av_log(cavlc_job(job)->h->avctx, AV_LOG_ERROR, "gray chroma\n");
    return true;
}

bool ff_vive_cavlcr_qp_error(uint64_t job, uint64_t cursor, uint64_t adjusted,
                            uint64_t delta, uint64_t maximum)
{
    AVCResidualPlane *j = cavlc_job(job);
    ff_vive_h26x_at(&j->sl->gb, cursor);
    j->sl->qscale = (int32_t)adjusted;
    av_log(j->h->avctx, AV_LOG_ERROR, "dquant out of range (%d) at %d %d\n",
           (int)delta, j->sl->mb_x, j->sl->mb_y);
    j->sl->qscale = maximum;
    return true;
}

bool ff_vive_cavlcr_quant(uint64_t job, uint64_t cursor, uint64_t qp, uint64_t scan,
                         uint64_t *cb, uint64_t *cr)
{
    AVCResidualPlane *j = cavlc_job(job);
    const H264Context *h = j->h;
    const uint8_t *const small[] = {h->zigzag_scan_q0, h->zigzag_scan, h->field_scan_q0, h->field_scan};
    const uint8_t *const large[] = {h->zigzag_scan8x8_cavlc_q0, h->zigzag_scan8x8_cavlc,
                                    h->field_scan8x8_cavlc_q0, h->field_scan8x8_cavlc};
    ff_vive_h26x_at(&j->sl->gb, cursor);
    j->sl->qscale = qp;
    *cb = j->sl->chroma_qp[0] = get_chroma_qp(h->ps.pps, 0, qp);
    *cr = j->sl->chroma_qp[1] = get_chroma_qp(h->ps.pps, 1, qp);
    j->scan4 = small[scan];
    j->scan8 = large[scan];
    return true;
}

bool ff_vive_cavlcr_clear_dc(uint64_t job, uint64_t plane)
{
    H264SliceContext *sl = cavlc_job(job)->sl;
    memset(sl->mb_luma_dc[plane], 0, sizeof(sl->mb_luma_dc[plane]));
    return true;
}

bool ff_vive_cavlcr_clear_cache(uint64_t job, uint64_t index, uint64_t side)
{
    H264SliceContext *sl = cavlc_job(job)->sl;
    fill_rectangle(&sl->non_zero_count_cache[scan8[index]], side, side, 8, 0, 1);
    return true;
}

bool ff_vive_cavlcr_luma_dc(uint64_t job, uint64_t plane)
{
    AVCResidualPlane *j = cavlc_job(job);
    return CAVLC_READ(j, j->sl->mb_luma_dc[plane], LUMA_DC_BLOCK_INDEX + plane,
                      j->scan4, NULL, 16, 16) >= 0;
}

bool ff_vive_cavlcr_block4(uint64_t job, uint64_t offset, uint64_t index, uint64_t skip,
                          uint64_t bank, uint64_t qp, uint64_t *nonzero)
{
    AVCResidualPlane *j = cavlc_job(job);
    int16_t *block = j->sl->mb + (offset << j->h->pixel_shift);
    if (CAVLC_READ(j, block, index, j->scan4 + skip,
                   j->h->ps.pps->dequant4_coeff[bank][qp], 16 - skip, 16) < 0)
        return false;
    *nonzero = j->sl->non_zero_count_cache[scan8[index]];
    return true;
}

bool ff_vive_cavlcr_block8(uint64_t job, uint64_t offset, uint64_t index, uint64_t sub,
                          uint64_t bank, uint64_t qp, uint64_t *nonzero)
{
    AVCResidualPlane *j = cavlc_job(job);
    int16_t *block = j->sl->mb + (offset << j->h->pixel_shift);
    if (CAVLC_READ(j, block, index, j->scan8 + 16 * sub,
                   j->h->ps.pps->dequant8_coeff[bank][qp], 16, 64) < 0)
        return false;
    *nonzero = j->sl->non_zero_count_cache[scan8[index]];
    return true;
}

bool ff_vive_cavlcr_store_count(uint64_t job, uint64_t index, uint64_t count)
{
    cavlc_job(job)->sl->non_zero_count_cache[scan8[index]] = count;
    return true;
}

bool ff_vive_cavlcr_chroma_dc(uint64_t job, uint64_t plane, uint64_t offset, uint64_t format)
{
    AVCResidualPlane *j = cavlc_job(job);
    int16_t *block = j->sl->mb + (offset << j->h->pixel_shift);
    const uint8_t *scan = format == 2 ? ff_h264_chroma422_dc_scan : ff_h264_chroma_dc_scan;
    return CAVLC_READ(j, block, CHROMA_DC_BLOCK_INDEX + plane, scan, NULL,
                      4 * format, 64 * format) >= 0;
}

bool ff_vive_cavlcr_publish_luma(uint64_t job, uint64_t pattern)
{
    AVCResidualPlane *j = cavlc_job(job);
    j->h->cbp_table[j->sl->mb_xy] |= pattern << 12;
    return true;
}

bool ff_vive_cavlcr_finish(uint64_t job)
{
    AVCResidualPlane *j = cavlc_job(job);
    j->h->cur_pic.qscale_table[j->sl->mb_xy] = j->sl->qscale;
    write_back_non_zero_count(j->h, j->sl);
    return true;
}

static int ff_vive_cavlc_residual(const H264Context *h, H264SliceContext *sl,
                                 unsigned mode, unsigned pattern, int dct8x8_allowed)
{
    AVCResidualPlane job = {h, sl};
    FFViveH26xBits bits = ff_vive_h26x_bits(&sl->gb);
    uint64_t status;
    if (!vive_avc_cavlc_residual(bits.data, bits.bytes, (uintptr_t)&job, bits.pos, bits.limit,
                                 mode, pattern, dct8x8_allowed, h->ps.sps->chroma_format_idc,
                                 h->ps.sps->bit_depth_luma, sl->qscale,
                                 (uint64_t)(int64_t)AVERROR_INVALIDDATA, &status))
        return -1;
    return (int)status;
}
