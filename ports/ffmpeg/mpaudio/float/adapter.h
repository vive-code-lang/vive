/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included after FFmpeg defines the decoder and its DSP callback table. */
#include "libavutil/mem_internal.h"
#include "vive_mp3_dct32.h"
#include "vive_mpa_synth_dispatch.h"
#include "vive_mpa_synth_dct.h"

typedef bool ViveMpaAntialias(uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                              uint64_t, uint64_t, uint64_t *);
extern ViveMpaAntialias vive_mp3_antialias_float, vive_mp3_antialias_host;

typedef bool ViveMpaWindow(const uint8_t *, size_t, const uint8_t *, size_t,
                           const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
extern ViveMpaWindow vive_mp3_float_window, vive_mp3_float_window_host;

bool vive_mp3_requant_float(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                            uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_mp3_requant_host(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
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

    if (!vive_mp3_requant_host(quant, 576 * 2, (const uint8_t *)exponents, 576 * 2,
                               (const uint8_t *)expval_table_float, sizeof(expval_table_float),
                               (const uint8_t *)ff_table_4_3_exp, sizeof(ff_table_4_3_exp),
                               (const uint8_t *)ff_table_4_3_value, sizeof(ff_table_4_3_value),
                               scratch, sizeof(scratch), (uint8_t *)g->sb_hybrid, sizeof(g->sb_hybrid),
                               pairs, HAVE_BIGENDIAN, &written))
        return AVERROR_INVALIDDATA;
    return written == 576 ? 0 : AVERROR_EXTERNAL;
}

static int vive_mp3_float_aa(GranuleDef *g)
{
    if (!MP3_KNOWN_AA_ORDER)
        return 0;
    uint8_t scratch[31 * 64];
    uint64_t boundaries;
    ViveMpaAntialias *const workers[] = {vive_mp3_antialias_float, vive_mp3_antialias_host};
    for (size_t i = 0; i < FF_ARRAY_ELEMS(workers); i++)
        if (workers[i]((uint8_t *)g->sb_hybrid, sizeof(g->sb_hybrid), scratch, sizeof(scratch),
                       g->block_type, g->switch_point, HAVE_BIGENDIAN, &boundaries))
            return 1;
    return 0;
}

typedef bool ViveMpaHybrid(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                           const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *);
extern ViveMpaHybrid vive_mp3_imdct_float, vive_mp3_imdct_host;

#if ARCH_X86
int ff_vive_mpa_imdct36_order(const MPADSPContext *);
#endif

static bool vive_mp3_float_hybrid(MPADecodeContext *s, GranuleDef *g, float *out, float *history)
{
#if ARCH_X86
    const int packed = ff_vive_mpa_imdct36_order(&s->mpadsp);
#else
    const int packed = s->mpadsp.imdct36_blocks_float == ff_imdct36_blocks_float ? 0 : -1;
#endif
    if (!MP3_KNOWN_SCALAR_ORDER || packed < 0)
        return false;
    uint8_t scratch[144];
    uint64_t active;
    const int scalar_order = mp3_imdct_scalar_order(MP3_SCALAR_CONTRACTION);
    ViveMpaHybrid *const workers[] = {vive_mp3_imdct_float, vive_mp3_imdct_host};
    for (size_t i = 0; i < FF_ARRAY_ELEMS(workers); i++)
        if (workers[i]((uint8_t *)g->sb_hybrid, sizeof(g->sb_hybrid),
                       (uint8_t *)history, sizeof(s->mdct_buf[0]), (uint8_t *)out, 18 * SBLIMIT * sizeof(*out),
                       (const uint8_t *)ff_mdct_win_float, sizeof(ff_mdct_win_float), scratch, sizeof(scratch),
                       g->block_type, g->switch_point, HAVE_BIGENDIAN, packed, scalar_order, &active))
            return true;
    return false;
}

static int vive_mp3_float_slot(MPADecodeContext *s, int ch, int slot, float *pcm, int stride)
{
    LOCAL_ALIGNED_32(float, dct, [32]);
    float output[32];
    const int offset = s->synth_buf_offset[ch];
    float *history = s->synth_buf[ch] + offset;
    const int scalar = s->mpadsp.apply_window_float == ff_mpadsp_apply_window_float;
    uint64_t samples;

    const int path = vive_mpa_float_window_order(&s->mpadsp, stride);
    if (path < 0)
        return 0;
    const int dct_order = mp3_dct32_profile(&s->mpadsp);
    if (!vive_mpa_float_dct(dct, s->sb_samples[ch][slot], dct_order))
        return 0;
    ViveMpaWindow *const windows[] = {vive_mp3_float_window, vive_mp3_float_window_host};
    bool accepted = false;
    for (size_t i = 0; i < FF_ARRAY_ELEMS(windows); i++) {
        if (windows[i]((const uint8_t *)history, 512 * sizeof(float), (const uint8_t *)dct, 32 * sizeof(float),
                       (const uint8_t *)ff_mpa_synth_window_float, 768 * sizeof(float),
                       (uint8_t *)output, sizeof(output), path, (uint32_t)s->dither_state, &samples)) {
            accepted = true;
            break;
        }
    }
    if (!accepted)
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
