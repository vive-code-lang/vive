/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MPAUDIO_ADAPTER_H
#define VIVE_MPAUDIO_ADAPTER_H
#include "vive_mpaudio.h"
#include "libavutil/intreadwrite.h"

#include "vive_mpa_header_fields.h"

static int vive_mpa_packet_header(MPADecodeContext *s, const uint8_t *packet, int size)
{
    ViveMpaFields info;
    uint64_t bytes;
    if (!vive_mpa_header(packet, size, (uint8_t *)&info, sizeof(info), &bytes))
        return AVERROR_INVALIDDATA;
    return vive_mpa_assign_header((MPADecodeHeader *)s, &info, bytes);
}

static int vive_mp3_side_bytes(const MPADecodeContext *s)
{
    return s->lsf ? (s->nb_channels == 1 ? 9 : 17) : (s->nb_channels == 1 ? 17 : 32);
}

static int vive_mp3_admitted(const MPADecodeContext *s, int payload_bytes)
{
    return s->layer == 3 &&
           payload_bytes >= 2 * s->error_protection + vive_mp3_side_bytes(s);
}

static int vive_mp3_granules(MPADecodeContext *s, int *granules, int *backstep)
{
    uint8_t rows[4 * 32];
    const uint8_t *wire = s->gb.buffer - HEADER_SIZE;
    size_t bytes = HEADER_SIZE + (s->gb.size_in_bits >> 3);
    int side = vive_mp3_side_bytes(s);
    uint64_t offset, back, reason, cursor, complete;
    int ret;
    ret = handle_crc(s, side * 8);
    if (ret < 0) {
        int prefix = s->lsf ? 8 + s->nb_channels : (s->nb_channels == 1 ? 18 : 20);
        skip_bits_long(&s->gb, prefix);
        return ret;
    }
    if (!vive_mp3_side_fields(wire, bytes, rows, sizeof(rows), s->sample_rate_index,
                              s->nb_channels, s->mode_ext, s->error_protection,
                              &offset, &back, &reason, &cursor, &complete))
        return AVERROR_INVALIDDATA;
    if (offset != HEADER_SIZE + 2 * s->error_protection + side || back > BACKSTEP_SIZE)
        return AVERROR_EXTERNAL;
    *backstep = back;
    *granules = s->lsf ? 1 : 2;
    skip_bits_long(&s->gb, (int)(cursor - HEADER_SIZE * 8) - get_bits_count(&s->gb));
    for (int gr = 0; gr < *granules; ++gr) {
        for (int ch = 0; ch < s->nb_channels; ++ch) {
            if (gr * s->nb_channels + ch == complete) {
                av_log(s->avctx, AV_LOG_ERROR, "%s\n",
                       reason == 1 ? "big_values too big" : "invalid block type");
                return AVERROR_INVALIDDATA;
            }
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
            if (s->sample_rate_index == 8 && g->block_type == 2 && g->switch_point)
                avpriv_request_sample(s->avctx, "switch point in 8khz");
        }
    }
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

#if USE_FLOATS
static void vive_mp3_small(INTFLOAT *dest, const void *magnitude, int negative)
{
    uint32_t bits = AV_RN32A(magnitude);
    bits ^= (uint32_t)negative << 31;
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

#endif

#if !USE_FLOATS || defined(VIVE_FLOAT_REQUANT)
/* The classified reader can leave a symbol to FFmpeg when its physical input
 * ends early. These two operations retain FFmpeg's padded GetBitContext. */
static int vive_mp3_padded_value(MPADecodeContext *s, int magnitude, int linbits)
{
    if (magnitude == 15)
        magnitude += get_bitsz(&s->gb, linbits);
    return magnitude && get_bits1(&s->gb) ? -magnitude : magnitude;
}
static uint32_t vive_mp3_padded_pair(MPADecodeContext *s, const VLCElem *table, int linbits)
{
    int code = get_vlc2(&s->gb, table, 7, 3);
    uint16_t x = vive_mp3_padded_value(s, code >> 5, linbits);
    uint16_t y = vive_mp3_padded_value(s, code & 15, linbits);
    return x | (uint32_t)y << 16;
}
static uint32_t vive_mp3_padded_quad(MPADecodeContext *s, const VLC *vlc)
{
    int code = get_vlc2(&s->gb, vlc->table, vlc->bits, 1);
    uint32_t values = 0;
    for (int j = 0; j < 4; ++j) {
        if (code & (8 >> j)) {
            uint8_t value = get_bits1(&s->gb) ? -1 : 1;
            values |= (uint32_t)value << (8 * j);
        }
    }
    return values;
}

#endif

#if !USE_FLOATS
static int vive_mp3_requant(GranuleDef *g, const uint8_t *quant, const int16_t *exponents, int pairs)
{
    uint8_t work[576 * 4];
    uint64_t written;
    if (!vive_mp3_requant_fixed(quant, 576 * 2, (const uint8_t *)exponents, 576 * 2,
                                (const uint8_t *)expval_table_fixed, sizeof(expval_table_fixed),
                                (const uint8_t *)ff_table_4_3_exp, sizeof(ff_table_4_3_exp),
                                (const uint8_t *)ff_table_4_3_value, sizeof(ff_table_4_3_value),
                                work, sizeof(work), (uint8_t *)g->sb_hybrid, sizeof(g->sb_hybrid),
                                pairs, HAVE_BIGENDIAN, &written))
        return AVERROR_INVALIDDATA;
    return written == 576 ? 0 : AVERROR_EXTERNAL;
}

static int vive_mp3_imdct(GranuleDef *g, INTFLOAT *samples, INTFLOAT *overlap)
{
    uint8_t scratch[18 * 4];
    uint64_t bands;
    if (!vive_mp3_imdct_fixed((uint8_t *)g->sb_hybrid, sizeof(g->sb_hybrid),
                              (uint8_t *)overlap, 576 * sizeof(*overlap),
                              (uint8_t *)samples, 576 * sizeof(*samples),
                              (const uint8_t *)ff_mdct_win_fixed, sizeof(ff_mdct_win_fixed),
                              scratch, sizeof(scratch), g->block_type, g->switch_point, HAVE_BIGENDIAN, &bands))
        return AVERROR_INVALIDDATA;
    return bands && bands <= 32 ? 0 : AVERROR_EXTERNAL;
}

static int vive_mp3_synthesis(MPADecodeContext *s, int ch, int slot, OUT_INT *samples, int stride)
{
    uint8_t scratch[32 * 4];
    uint64_t next, residual;
    /* A packed channel begins at its own sample and ends at the 32nd. */
    size_t extent = sizeof(*samples) * (31 * stride + 1);
    if (!vive_mp3_synth_fixed((const uint8_t *)s->sb_samples[ch][slot], sizeof(s->sb_samples[ch][slot]),
                              (uint8_t *)s->synth_buf[ch], sizeof(s->synth_buf[ch]), scratch, sizeof(scratch),
                              (uint8_t *)samples, extent, s->synth_buf_offset[ch], (uint32_t)s->dither_state,
                              stride, HAVE_BIGENDIAN, &next, &residual))
        return AVERROR_INVALIDDATA;
    if (next >= 512 || (next & 31) || residual > UINT32_MAX)
        return AVERROR_EXTERNAL;
    s->synth_buf_offset[ch] = next;
    s->dither_state = (int32_t)(uint32_t)residual;
    return 0;
}
#endif

static int vive_mp3_stereo(MPADecodeContext *s, GranuleDef *left, GranuleDef *right)
{
    uint64_t lines;
    if (!RENAME(vive_mp3_stereo)((uint8_t *)left->sb_hybrid, sizeof(left->sb_hybrid),
                               (uint8_t *)right->sb_hybrid, sizeof(right->sb_hybrid),
                               right->scale_factors, sizeof(right->scale_factors), s->sample_rate_index,
                               right->block_type, right->switch_point, s->lsf, right->scalefac_compress,
                               s->mode_ext, HAVE_BIGENDIAN, &lines))
        return USE_FLOATS ? 0 : AVERROR_INVALIDDATA;
    return lines <= 576 ? 1 : AVERROR_EXTERNAL;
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
