/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "encoder_api.h"
#include "span.h"

static inline MPVEncContext *vmec_context(uint64_t handle)
{
    return (MPVEncContext *)(uintptr_t)handle;
}

bool vmec_diff(const uint8_t *a, size_t an, const uint8_t *b, size_t bn,
               uint8_t *block, size_t n, uint64_t h, uint64_t origin, uint64_t pitch)
{
    vmec_context(h)->pdsp.diff_pixels_unaligned((int16_t *)block, a + origin, b + origin,
                                                (ptrdiff_t)pitch);
    return true;
}
bool vmec_packed_diff(const uint8_t *pixels, size_t pn, uint8_t *block, size_t n, uint64_t h)
{
    vmec_context(h)->pdsp.diff_pixels((int16_t *)block, pixels, pixels + 64, 8);
    return true;
}
bool vmec_fdct(uint8_t *block, size_t n, uint64_t h)
{
    vmec_context(h)->fdsp.fdct((int16_t *)block);
    return true;
}
bool vmec_sum(const uint8_t *block, size_t n, uint64_t h, uint64_t *sum)
{
    *sum = vmec_context(h)->sum_abs_dctelem((const int16_t *)block);
    return true;
}
bool vmec_inter_mode(uint64_t h)
{
    vmec_context(h)->c.mb_intra = 0;
    return true;
}
bool vmec_escape(uint64_t h, uint64_t *bits)
{
    *bits = vmec_context(h)->ac_esc_length;
    return true;
}
bool vmec_qscale(uint64_t h, uint64_t *scale)
{
    *scale = vmec_context(h)->c.qscale;
    return true;
}
bool vmec_quantize(uint8_t *block, size_t n, uint64_t h, uint64_t *last)
{
    MPVEncContext *s = vmec_context(h);
    int overflow;
    *last = s->c.block_last_index[0] = s->dct_quantize(s, (int16_t *)block, 0, s->c.qscale, &overflow);
    return true;
}
bool vmec_rate(const uint8_t *block, size_t n, uint64_t h, uint64_t last, uint64_t escape,
               uint64_t *bits, uint64_t *intra)
{
    const MPVEncContext *s = vmec_context(h);
    *intra = !!s->c.mb_intra;
    const uint8_t *len = *intra ? s->intra_ac_vlc_length : s->inter_ac_vlc_length;
    const uint8_t *end = *intra ? s->intra_ac_vlc_last_length : s->inter_ac_vlc_last_length;
    const uint8_t *scan = s->c.intra_scantable.permutated;
    const uint8_t *dc = *intra ? s->luma_dc_vlc_length : NULL;
    if ((int64_t)last >= (int)*intra)
        av_assert2(((const int16_t *)block)[scan[last]]);
    return vive_me_coefficient_bits(block, n, scan, 64, len, len ? 64 * 128 : 0,
                                    end, end ? 64 * 128 : 0, dc, dc ? 512 : 0,
                                    last, *intra, escape, HAVE_BIGENDIAN, bits);
}
bool vmec_unquantize(uint8_t *block, size_t n, uint64_t h, uint64_t intra)
{
    MPVEncContext *s = vmec_context(h);
    (intra ? s->c.dct_unquantize_intra : s->c.dct_unquantize_inter)(&s->c, (int16_t *)block, 0,
                                                                     s->c.qscale);
    return true;
}
bool vmec_idct(uint8_t *block, size_t n)
{
    ff_simple_idct_int16_8bit((int16_t *)block);
    return true;
}
bool vmec_add(uint8_t *pixels, size_t pn, uint8_t *block, size_t n, uint64_t h)
{
    vmec_context(h)->c.idsp.idct_add(pixels + 64, 8, (int16_t *)block);
    return true;
}
bool vmec_sse(const uint8_t *pixels, size_t n, uint64_t h, uint64_t *score)
{
    *score = vmec_context(h)->sse_cmp[1](NULL, pixels + 64, pixels, 8, 8);
    return true;
}

enum MeEncoderMetric { ME_DCT_SAD, ME_DCT_MAX, ME_QUANT_PSNR, ME_BIT_COST, ME_RD_COST };

static inline int me_encoder_8(ME_CMP_ARGS, enum MeEncoderMetric metric)
{
    LOCAL_ALIGNED_16(int16_t, block, [64]);
    LOCAL_ALIGNED_16(uint8_t, scratch, [128]);
    const MePixelSpan src = me_pixel_span(a, stride, 8, 8), ref = me_pixel_span(b, stride, 8, 8);
    uint64_t score = 0;
    vive_me_encoder_score(src.data, src.bytes, ref.data, ref.bytes, (uint8_t *)block, 128,
                          scratch, 128, (uintptr_t)ctx, metric, src.origin, stride, HAVE_BIGENDIAN,
                          &score);
    return (int)score;
}

#define ME_ENCODER_SCORE(name, metric) \
static int name(ME_CMP_ARGS) { return me_encoder_8(ctx, a, b, stride, h, metric); }
ME_ENCODER_SCORE(dct_sad8x8_c, ME_DCT_SAD)
ME_ENCODER_SCORE(dct_max8x8_c, ME_DCT_MAX)
ME_ENCODER_SCORE(quant_psnr8x8_c, ME_QUANT_PSNR)
ME_ENCODER_SCORE(bit8x8_c, ME_BIT_COST)
ME_ENCODER_SCORE(rd8x8_c, ME_RD_COST)
#undef ME_ENCODER_SCORE

#if CONFIG_GPL
static int dct264_sad8x8_c(ME_CMP_ARGS)
{
    LOCAL_ALIGNED_16(int16_t, block, [64]);
    const MePixelSpan src = me_pixel_span(a, stride, 8, 8), ref = me_pixel_span(b, stride, 8, 8);
    uint64_t score = 0;
    vive_me_encoder_dct264(src.data, src.bytes, ref.data, ref.bytes, (uint8_t *)block, 128,
                           (uintptr_t)ctx, src.origin, stride, HAVE_BIGENDIAN, &score);
    return (int)score;
}
#endif
