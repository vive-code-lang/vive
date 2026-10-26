/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MPAUDIO_ADAPTER_H
#define VIVE_MPAUDIO_ADAPTER_H
#include "vive_mpaudio.h"
#include "libavutil/intreadwrite.h"

static int vive_mp3_header(MPADecodeContext *s, const uint8_t *packet, int size)
{
    uint8_t info[48];
    uint64_t bytes;
    if (!vive_mpa_header(packet, size, info, sizeof(info), &bytes))
        return AVERROR_INVALIDDATA;
    if (!bytes)
        return 1;  /* Upstream's free-format decoder result. */
    if (bytes < HEADER_SIZE || bytes > INT_MAX)
        return AVERROR_EXTERNAL;
    s->frame_size        = bytes;
    s->layer             = AV_RL32(info);
    s->sample_rate       = AV_RL32(info + 4);
    s->bit_rate          = AV_RL32(info + 8);
    s->nb_channels       = AV_RL32(info + 16);
    s->sample_rate_index = AV_RL32(info + 20);
    s->lsf               = AV_RL32(info + 24);
    s->mode              = AV_RL32(info + 28);
    s->mode_ext          = AV_RL32(info + 32);
    s->error_protection  = AV_RL32(info + 36);
    return 0;
}

static int vive_mp3_side_bytes(const MPADecodeContext *s)
{
    return s->lsf ? (s->nb_channels == 1 ? 9 : 17) : (s->nb_channels == 1 ? 17 : 32);
}

static int vive_mp3_granules(MPADecodeContext *s, int *granules, int *backstep)
{
    uint8_t rows[4 * 32];
    const uint8_t *wire = s->gb.buffer - HEADER_SIZE;
    size_t bytes = HEADER_SIZE + (s->gb.size_in_bits >> 3);
    int side = vive_mp3_side_bytes(s);
    uint64_t offset, back;
    int ret;
    ret = handle_crc(s, side * 8);
    if (ret < 0)
        return ret;
    if (!vive_mp3_side_info(wire, bytes, rows, sizeof(rows), &offset, &back))
        return AVERROR_INVALIDDATA;
    if (offset != HEADER_SIZE + 2 * s->error_protection + side || back > BACKSTEP_SIZE)
        return AVERROR_EXTERNAL;
    *backstep = back;
    *granules = s->lsf ? 1 : 2;
    for (int gr = 0; gr < *granules; ++gr) {
        for (int ch = 0; ch < s->nb_channels; ++ch) {
            const uint8_t *r = rows + 32 * (gr * s->nb_channels + ch);
            GranuleDef *g = &s->granules[ch][gr];
            g->part2_3_length     = AV_RL16(r);
            g->big_values         = AV_RL16(r + 2);
            g->global_gain        = (int16_t)AV_RL16(r + 4);
            g->scalefac_compress  = AV_RL16(r + 6);
            g->block_type         = r[8];
            g->switch_point       = r[9];
            for (int i = 0; i < 3; ++i) {
                g->table_select[i] = r[10+i];
                g->subblock_gain[i] = r[13+i];
                g->region_size[i] = AV_RL16(r + 20 + 2*i);
            }
            g->preflag            = r[16];
            g->scalefac_scale     = r[17];
            g->count1table_select = r[18];
            g->scfsi              = r[19];
            g->short_start        = r[26];
            g->long_end           = r[27];
        }
    }
    skip_bits_long(&s->gb, (offset - HEADER_SIZE) * 8 - get_bits_count(&s->gb));
    return 0;
}

/* Return zero only for stock's padded-input/over-budget scalefactor behavior.
 * An admitted call must succeed or terminate the frame. */
static int vive_mp3_scales(MPADecodeContext *s, GranuleDef *g, int ch, int pos)
{
    int intensity = s->lsf && (s->mode_ext & MODE_EXT_I_STEREO) && ch == 1;
    int scfsi = s->lsf ? 0 : g->scfsi;
    uint64_t bits, next, preflag;
    const uint8_t *prior = NULL;
    if (!vive_mp3_scalefactor_bits(s->lsf, g->scalefac_compress, g->block_type,
                                   g->switch_point, scfsi, intensity, &bits))
        return AVERROR_INVALIDDATA;
    if (bits > sizeof(g->scale_factors) * CHAR_BIT)
        return AVERROR_EXTERNAL;
    if (pos < 0 || pos > s->gb.size_in_bits || bits > g->part2_3_length ||
        bits > (unsigned)(s->gb.size_in_bits - pos))
        return 0;
    if (scfsi && g->block_type != 2)
        prior = s->granules[ch][0].scale_factors;
    if (!vive_mp3_scalefactors(s->gb.buffer, s->gb.size_in_bits >> 3, prior,
                              prior ? sizeof(g->scale_factors) : 0, g->scale_factors,
                              sizeof(g->scale_factors), pos, g->part2_3_length, s->lsf,
                              g->scalefac_compress, g->block_type, g->switch_point, scfsi,
                              intensity, g->preflag, &next, &preflag))
        return AVERROR_INVALIDDATA;
    if (next != pos + bits || preflag > 1)
        return AVERROR_EXTERNAL;
    skip_bits_long(&s->gb, (int)bits);
    g->preflag = preflag;
    return 1;
}

static int vive_mp3_exponents_for(MPADecodeContext *s, GranuleDef *g, int16_t *exponents)
{
    int short_block = g->block_type == 2;
    uint64_t written;
    if (!vive_mp3_exponents(g->scale_factors, sizeof(g->scale_factors), (uint8_t *)exponents,
                            576 * sizeof(*exponents), s->sample_rate_index, g->block_type,
                            g->switch_point, (int64_t)g->global_gain, g->scalefac_scale, g->preflag,
                            short_block ? g->subblock_gain[0] : 0, short_block ? g->subblock_gain[1] : 0,
                            short_block ? g->subblock_gain[2] : 0, HAVE_BIGENDIAN, &written))
        return AVERROR_INVALIDDATA;
    return written == 576 * sizeof(*exponents) ? 0 : AVERROR_EXTERNAL;
}

/* The stock decoder can complete a symbol just past its logical granule,
 * then rewind. Signing and linbits belong to the same bounded checked read.
 * Incomplete physical input selects stock's padded-reader behavior. */
static int vive_mp3_signed(MPADecodeContext *s, int pos, int end, int book, uint32_t *values)
{
    uint64_t complete, next, packed;
    int limit = end + (book < 32 ? 47 : 10);
    if (pos < 0)
        return 0;
    if (!vive_mp3_huff_try(s->gb.buffer, s->gb.size_in_bits >> 3, pos, limit, book,
                           &complete, &next, &packed))
        return AVERROR_INVALIDDATA;
    if (!complete)
        return next == (unsigned)pos && !packed ? 0 : AVERROR_EXTERNAL;
    if (complete != 1 || next <= (unsigned)pos || next > (unsigned)FFMIN(limit, s->gb.size_in_bits) ||
        packed > UINT32_MAX)
        return AVERROR_EXTERNAL;
    if (book < 32) {
        if (abs((int16_t)packed) > 8206 || abs((int16_t)(packed >> 16)) > 8206)
            return AVERROR_EXTERNAL;
    } else {
        for (int i = 0; i < 4; ++i)
            if (abs((int8_t)(packed >> (8 * i))) > 1)
                return AVERROR_EXTERNAL;
    }
    skip_bits_long(&s->gb, (int)next - pos);
    *values = packed;
    return 1;
}

static void vive_mp3_small(INTFLOAT *dest, const void *magnitude, int negative)
{
    uint32_t bits = AV_RN32A(magnitude);
#if USE_FLOATS
    bits ^= (uint32_t)negative << 31;
#else
    if (negative)
        bits = 0U - bits;
#endif
    AV_WN32A(dest, bits);
}

static void vive_mp3_pair_value(INTFLOAT *dest, int sample, int exponent)
{
    int magnitude = abs(sample);
    if (!magnitude) {
        *dest = 0;
    } else if (magnitude < 15) {
        vive_mp3_small(dest, RENAME(expval_table)[exponent] + magnitude, sample < 0);
    } else {
        int value = l3_unscale(magnitude, exponent);
        *dest = sample < 0 ? -value : value;
    }
}

static int vive_mp3_spectral(MPADecodeContext *s, GranuleDef *g)
{
    uint8_t scratch[3 * 66 * 4];
    uint8_t *hybrid = (uint8_t *)g->sb_hybrid;
    uint64_t count;
    if (!vive_mp3_reorder(hybrid, sizeof(g->sb_hybrid), scratch, sizeof(scratch),
                          s->sample_rate_index, g->block_type, g->switch_point, &count))
        return AVERROR_INVALIDDATA;
#if !USE_FLOATS && !HAVE_MIPSDSP
    if (!vive_mp3_antialias_fixed(hybrid, sizeof(g->sb_hybrid), g->block_type, g->switch_point,
                                  HAVE_BIGENDIAN, &count))
        return AVERROR_INVALIDDATA;
#endif
    return 0;
}
#endif
