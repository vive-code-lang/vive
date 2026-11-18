/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MPAUDIO_ADAPTER_H
#define VIVE_MPAUDIO_ADAPTER_H
#include "vive_mpaudio.h"
#include "libavutil/intreadwrite.h"

#include "vive_mpa_header_fields.h"

static int vive_mp3_side_bytes(const MPADecodeContext *s)
{
    return s->lsf ? (s->nb_channels == 1 ? 9 : 17) : (s->nb_channels == 1 ? 17 : 32);
}

static uint64_t vive_mpa_cursor_limit(const GetBitContext *gb)
{
    return UNCHECKED_BITSTREAM_READER ? UINT64_MAX : (uint64_t)gb->size_in_bits + 8;
}

static size_t vive_mpa_reader_storage(const MPADecodeContext *s)
{
    return s->gb.buffer == s->last_buf ? sizeof(s->last_buf) :
           get_bits_bytesize(&s->gb, 1) + AV_INPUT_BUFFER_PADDING_SIZE;
}

static int vive_mp3_granules(MPADecodeContext *s, int *granules, int *backstep)
{
    uint8_t rows[4 * 32];
    const uint8_t *wire = s->gb.buffer - HEADER_SIZE;
    size_t bytes = HEADER_SIZE + vive_mpa_reader_storage(s);
    uint64_t limit = UNCHECKED_BITSTREAM_READER ? UINT64_MAX :
                     HEADER_SIZE * 8 + vive_mpa_cursor_limit(&s->gb);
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
                              s->nb_channels, s->mode_ext, s->error_protection, limit,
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

static int vive_mp3_scales(MPADecodeContext *s, GranuleDef *g, int ch, int pos)
{
    int intensity = s->lsf && (s->mode_ext & MODE_EXT_I_STEREO) && ch == 1;
    int scfsi = s->lsf ? 0 : g->scfsi;
    const uint8_t *prior = scfsi && g->block_type != 2 ? s->granules[ch][0].scale_factors : NULL;
    size_t size = sizeof(g->scale_factors);
    uint64_t bits, next, preflag, limit = vive_mpa_cursor_limit(&s->gb);
    if (!vive_mp3_scalefactor_bits(s->lsf, g->scalefac_compress, g->block_type,
                                   g->switch_point, scfsi, intensity, &bits))
        return AVERROR_INVALIDDATA;
    if (bits > size * CHAR_BIT || pos < 0)
        return AVERROR_EXTERNAL;
    bool ok;
    if (pos <= s->gb.size_in_bits && bits <= g->part2_3_length && bits <= s->gb.size_in_bits - pos) {
        ok = vive_mp3_scalefactors(s->gb.buffer, s->gb.size_in_bits >> 3, prior, prior ? size : 0,
                                   g->scale_factors, size, pos, g->part2_3_length, s->lsf,
                                   g->scalefac_compress, g->block_type, g->switch_point, scfsi,
                                   intensity, g->preflag, &next, &preflag);
    } else {
        ok = vive_mp3_scalefactors_padded(s->gb.buffer, vive_mpa_reader_storage(s), prior, prior ? size : 0,
                                          g->scale_factors, size, pos, s->lsf, g->scalefac_compress,
                                          g->block_type, g->switch_point, scfsi, intensity, g->preflag,
                                          limit, &next, &preflag);
    }
    if (!ok)
        return AVERROR_INVALIDDATA;
    if (next != FFMIN(limit, pos + bits) || preflag > 1)
        return AVERROR_EXTERNAL;
    skip_bits_long(&s->gb, (int)next - pos);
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

#if USE_FLOATS
#include "vive_mp3_stereo_order.h"
#endif

static int vive_mp3_stereo(MPADecodeContext *s, GranuleDef *left, GranuleDef *right)
{
    uint64_t lines;
#if USE_FLOATS
    ViveMpaStereoFloat *const workers[] = {vive_mp3_stereo_registered, vive_mp3_stereo_host};
    for (size_t i = 0; i < FF_ARRAY_ELEMS(workers); i++)
        if (workers[i]((uint8_t *)left->sb_hybrid, sizeof(left->sb_hybrid),
                       (uint8_t *)right->sb_hybrid, sizeof(right->sb_hybrid),
                       right->scale_factors, sizeof(right->scale_factors),
                       (const uint8_t *)is_table_lsf, sizeof(is_table_lsf), s->sample_rate_index,
                       right->block_type, right->switch_point, s->lsf, right->scalefac_compress,
                       s->mode_ext, HAVE_BIGENDIAN, mp3_stereo_order(s->butterflies_float), &lines))
            return lines <= 576 ? 1 : AVERROR_EXTERNAL;
#else
    if (vive_mp3_stereo_fixed((uint8_t *)left->sb_hybrid, sizeof(left->sb_hybrid),
                              (uint8_t *)right->sb_hybrid, sizeof(right->sb_hybrid),
                              right->scale_factors, sizeof(right->scale_factors), s->sample_rate_index,
                              right->block_type, right->switch_point, s->lsf, right->scalefac_compress,
                              s->mode_ext, HAVE_BIGENDIAN, &lines))
        return lines <= 576 ? 1 : AVERROR_EXTERNAL;
#endif
    return AVERROR_INVALIDDATA;
}

#endif
