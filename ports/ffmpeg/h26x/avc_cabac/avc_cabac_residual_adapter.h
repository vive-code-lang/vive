/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "avc_cabac_residual.h"
#include "avc_cabac_input.h"

static inline void avc_residual_block(const H264Context *h, H264SliceContext *sl,
                                      int16_t *block, int cat, int n, const uint8_t *scan,
                                      const uint32_t *qmul, int count, int dc, int chroma422)
{
    FFCabacView src = ff_vive_avc_cabac_input(h, &sl->cabac);
    /* Chroma DC scan entries address one DC coefficient per 4x4 sub-block. */
    size_t extent = dc && cat == 3 ? count * 16 : FFMAX(16, count);
    uint64_t low, range, used, pattern;
    av_assert0(vive_avc_cabac_residual(src.data, src.size, sl->cabac_state, sizeof(sl->cabac_state),
               sl->non_zero_count_cache, sizeof(sl->non_zero_count_cache), (uint8_t *)block,
               extent * (2 << h->pixel_shift), scan, count, (const uint8_t *)qmul,
               qmul ? extent * sizeof(*qmul) : 0, (uint32_t)sl->cabac.low, sl->cabac.range,
               src.end, ff_vive_cabac_read_mode(), MB_FIELD(sl), cat, n, scan8[n], count,
               dc, chroma422, CHROMA444(h), h->pixel_shift, HAVE_BIGENDIAN,
               (uint32_t)sl->left_cbp, (uint32_t)sl->top_cbp, &low, &range, &used, &pattern));
    ff_vive_cabac_advance(&sl->cabac, low, range, used);
    if (pattern)
        h->cbp_table[sl->mb_xy] |= pattern;
}

static inline void decode_cabac_residual_dc(const H264Context *h, H264SliceContext *sl,
                                            int16_t *block, int cat, int n,
                                            const uint8_t *scan, int count)
{
    avc_residual_block(h, sl, block, cat, n, scan, NULL, count, 1, 0);
}

static inline void decode_cabac_residual_dc_422(const H264Context *h, H264SliceContext *sl,
                                                int16_t *block, int cat, int n,
                                                const uint8_t *scan, int count)
{
    avc_residual_block(h, sl, block, cat, n, scan, NULL, count, 1, 1);
}

static inline void decode_cabac_residual_nondc(const H264Context *h, H264SliceContext *sl,
                                               int16_t *block, int cat, int n,
                                               const uint8_t *scan, const uint32_t *qmul,
                                               int count)
{
    avc_residual_block(h, sl, block, cat, n, scan, qmul, count, 0, 0);
}
