/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_MPV_QUANT_LOCAL
#include VIVE_MPV_QUANT_LOCAL
#else
#include "vive_mpv_quant.h"
#endif

av_cold void ff_init_scantable(const uint8_t *permutation, ScanTable *st, const uint8_t *scan)
{
    st->scantable = scan;
    vive_mpv_scan_table(permutation, 64, scan, 64, st->permutated, 64, st->raster_end, 64);
}

static void mpv_inverse(const MPVContext *s, int16_t *block, int n, int qscale,
                        int intra, int mpeg2, int mismatch)
{
    const uint16_t *matrix = intra ? s->intra_matrix : s->inter_matrix;
    vive_mpv_inverse_quant((uint8_t *)block, sizeof(*block) * 64,
                           s->intra_scantable.permutated, 64, (const uint8_t *)matrix, sizeof(*matrix) * 64,
                           s->block_last_index[n] + 1, qscale, n < 4 ? s->y_dc_scale : s->c_dc_scale,
                           intra, mpeg2, s->q_scale_type, mismatch, HAVE_BIGENDIAN);
}

static void dct_unquantize_mpeg1_intra_c(const MPVContext *s, int16_t *b, int n, int q)
{
    mpv_inverse(s, b, n, q, 1, 0, 0);
}

static void dct_unquantize_mpeg1_inter_c(const MPVContext *s, int16_t *b, int n, int q)
{
    mpv_inverse(s, b, n, q, 0, 0, 0);
}

static void dct_unquantize_mpeg2_intra_c(const MPVContext *s, int16_t *b, int n, int q)
{
    mpv_inverse(s, b, n, q, 1, 1, 0);
}

static void dct_unquantize_mpeg2_intra_bitexact(const MPVContext *s, int16_t *b, int n, int q)
{
    mpv_inverse(s, b, n, q, 1, 1, 1);
}

static void dct_unquantize_mpeg2_inter_c(const MPVContext *s, int16_t *b, int n, int q)
{
    mpv_inverse(s, b, n, q, 0, 1, 1);
}

static void dct_unquantize_h263_intra_c(const MPVContext *s, int16_t *b, int n, int q)
{
    vive_mpv_h263_quant((uint8_t *)b, sizeof(*b) * 64, s->intra_scantable.raster_end, 64,
                        s->block_last_index[n], q, n < 4 ? s->y_dc_scale : s->c_dc_scale,
                        1, s->h263_aic, s->ac_pred, HAVE_BIGENDIAN);
}

static void dct_unquantize_h263_inter_c(const MPVContext *s, int16_t *b, int n, int q)
{
    vive_mpv_h263_quant((uint8_t *)b, sizeof(*b) * 64, s->inter_scantable.raster_end, 64,
                        s->block_last_index[n], q, 0, 0, 0, 0, HAVE_BIGENDIAN);
}
