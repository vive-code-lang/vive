/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_spectrum.h"

#if !USE_FIXED
bool ff_vive_aac_block_float_scale(uint64_t job, uint8_t *bytes, size_t n, uint64_t factor)
{
    AACDecContext *ac = (void *)(uintptr_t)job;
    float *dst = (void *)bytes;
    ac->fdsp->vector_fmul_scalar(dst, dst, av_int2float(factor), n / sizeof(*dst));
    return true;
}
#endif

static int AAC_RENAME(vive_spectral_band)(AACDecContext *ac, GetBitContext *gb, uint8_t *out,
                                          size_t span, unsigned windows, int length, unsigned book, INTFLOAT scale)
{
    int start = get_bits_count(gb);
    unsigned index = book - 1;
    uint64_t end, overflow;
    uint64_t cap = UNCHECKED_BITSTREAM_READER ? UINT64_MAX : gb->size_in_bits_plus8;
#if USE_FIXED
    ViveAACSpectrum *run = vive_aac_spectral_fixed;
    uint32_t gain = scale;
    const uint8_t *values = NULL, *cubes = NULL;
    size_t value_bytes = 0, cube_bytes = 0;
#else
    ViveAACSpectrum *run = vive_aac_spectral_float;
    uint32_t gain = av_float2int(scale);
    const uint8_t *values = (const uint8_t *)ff_aac_codebook_vector_vals[index];
    const uint8_t *cubes = (const uint8_t *)ff_cbrt_tab;
    size_t value_bytes = ff_vive_aac_spectral_vector_bytes(index), cube_bytes = sizeof(ff_cbrt_tab);
#endif
    if (!run(gb->buffer, (gb->size_in_bits + 7) / 8 + AV_INPUT_BUFFER_PADDING_SIZE, start, cap,
             (const uint8_t *)ff_vlc_spectral[index], ff_vive_aac_spectral_table_bytes[index],
             values, value_bytes, cubes, cube_bytes, out, span, windows, length, book,
             gain, HAVE_BIGENDIAN, (uintptr_t)ac, &end, &overflow))
        return AVERROR_INVALIDDATA;
    if (overflow) {
        av_log(ac->avctx, AV_LOG_ERROR, "error in spectral data, ESC overflow\n");
        return AVERROR_INVALIDDATA;
    }
    skip_bits_long(gb, (int)end - start);
    return 0;
}
