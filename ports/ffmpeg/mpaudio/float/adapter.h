/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included after FFmpeg defines the decoder and its DSP callback table. */
#include "libavutil/mem_internal.h"
#include "mp3_window_order.h"
#include "vive_mp3_dct32.h"

bool vive_mp3_antialias_float(uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                              uint64_t, uint64_t, uint64_t *);
bool vive_mp3_float_window(const uint8_t *, size_t, const uint8_t *, size_t,
                           const uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t *);

bool vive_mp3_requant_float(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                            uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

static int vive_mp3_requant(GranuleDef *g, const uint8_t *quant, const int16_t *exponents, int pairs)
{
    uint8_t scratch[sizeof(g->sb_hybrid)];
    uint64_t written;
    if (vive_mp3_requant_float(quant, 576 * 2, (const uint8_t *)exponents, 576 * 2,
                               (const uint8_t *)expval_table_float, sizeof(expval_table_float),
                               (const uint8_t *)ff_table_4_3_exp, sizeof(ff_table_4_3_exp),
                               (const uint8_t *)ff_table_4_3_value, sizeof(ff_table_4_3_value),
                               scratch, sizeof(scratch), (uint8_t *)g->sb_hybrid, sizeof(g->sb_hybrid),
                               pairs, HAVE_BIGENDIAN, &written))
        return written == 576 ? 0 : AVERROR_EXTERNAL;

    /* The padded reader has already advanced. Keep FFmpeg's native arithmetic
     * for a caller whose active FP environment the checked converter cannot use. */
    for (int i = 0; i < 576; i++) {
        int sample = (int16_t)AV_RL16(quant + 2 * i);
        if (i < pairs * 2)
            vive_mp3_pair_value(g->sb_hybrid + i, sample, exponents[i & ~1]);
        else if (sample)
            vive_mp3_small(g->sb_hybrid + i, exp_table_float + exponents[i], sample < 0);
        else
            g->sb_hybrid[i] = 0;
    }
    return 0;
}

static int vive_mp3_float_aa(GranuleDef *g)
{
    if (!MP3_KNOWN_SCALAR_ORDER)
        return 0;
    uint8_t scratch[31 * 64];
    uint64_t boundaries;
    return vive_mp3_antialias_float((uint8_t *)g->sb_hybrid, sizeof(g->sb_hybrid),
                                    scratch, sizeof(scratch), g->block_type,
                                    g->switch_point, HAVE_BIGENDIAN, &boundaries);
}

bool vive_mp3_imdct_float(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                          const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t *);

static bool vive_mp3_float_hybrid(MPADecodeContext *s, GranuleDef *g, float *out, float *history)
{
    const int packed = s->mpadsp.imdct36_blocks_float != ff_imdct36_blocks_float;
    if (!MP3_KNOWN_SCALAR_ORDER || (packed && !ARCH_X86))
        return false;
    uint8_t scratch[144];
    uint64_t active;
    return vive_mp3_imdct_float((uint8_t *)g->sb_hybrid, sizeof(g->sb_hybrid),
                                (uint8_t *)history, sizeof(s->mdct_buf[0]),
                                (uint8_t *)out, 18 * SBLIMIT * sizeof(*out),
                                (const uint8_t *)ff_mdct_win_float, sizeof(ff_mdct_win_float),
                                scratch, sizeof(scratch), g->block_type, g->switch_point,
                                HAVE_BIGENDIAN, packed, MP3_SCALAR_CONTRACTION, &active);
}

static int vive_mp3_float_slot(MPADecodeContext *s, int ch, int slot, float *pcm, int stride)
{
    LOCAL_ALIGNED_32(float, dct, [32]);
    float output[32];
    const int offset = s->synth_buf_offset[ch];
    float *history = s->synth_buf[ch] + offset;
    const int scalar = s->mpadsp.apply_window_float == ff_mpadsp_apply_window_float;
    uint64_t samples;

    const int path = mp3_window_order(scalar, stride);
    if (path < 0)
        return 0;
    if (!vive_mp3_dct32_block(&s->mpadsp, s->sb_samples[ch][slot], dct, output))
        return 0;
    if (!vive_mp3_float_window((const uint8_t *)history, 512 * sizeof(float),
                               (const uint8_t *)dct, 32 * sizeof(float),
                               (const uint8_t *)ff_mpa_synth_window_float, 768 * sizeof(float),
                               (uint8_t *)output, sizeof(output),
                               path,
                               (uint32_t)s->dither_state, &samples))
        return 0;
    /* Publish the DCT history and the matching output only after admission. */
    memcpy(history, dct, 32 * sizeof(float));
    memcpy(history + 512, dct, 32 * sizeof(float));
    for (int i = 0; i < 32; i++)
        pcm[i * stride] = output[i];
    s->synth_buf_offset[ch] = (offset - 32) & 511;
    if (scalar)
        s->dither_state = 0;
    return 1;
}
