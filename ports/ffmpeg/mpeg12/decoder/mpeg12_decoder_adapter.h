/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_MPEG12_DECODER_LOCAL
#include VIVE_MPEG12_DECODER_LOCAL
#else
#include "vive_mpeg12_decoder.h"
#endif
#include "libavutil/bswap.h"

#define MPEG12_IN(a) (const uint8_t *)(a), sizeof(a)
#define MPEG12_EDIT(a) (uint8_t *)(a), sizeof(a)
#define MPEG12_MATRICES(s) MPEG12_EDIT((s)->chroma_intra_matrix), MPEG12_EDIT((s)->intra_matrix), \
                           MPEG12_EDIT((s)->chroma_inter_matrix), MPEG12_EDIT((s)->inter_matrix)
#define MPEG12_DEFAULTS (const uint8_t *)ff_mpeg1_default_intra_matrix, 64 * sizeof(uint16_t), \
                        (const uint8_t *)ff_mpeg1_default_non_intra_matrix, 64 * sizeof(uint16_t)
#define MPEG12_BUFFER(g) (g)->buffer, ((((unsigned)(g)->size_in_bits + 7) >> 3) + AV_INPUT_BUFFER_PADDING_SIZE)

static void mpeg12_decoder_words(uint64_t *words, size_t count)
{
    for (size_t i = 0; i < count; i++)
        words[i] = av_le2ne64(words[i]);
}

static void mpeg12_matrix_message(AVCodecContext *c, unsigned event)
{
    if (event & 255)
        av_log(c, AV_LOG_DEBUG, "intra matrix specifies invalid DC quantizer %d, ignoring\n", event & 255);
    if (event & 256)
        av_log(c, AV_LOG_ERROR, "matrix damaged\n");
}

static int mpeg1_decode_picture(AVCodecContext *av, const uint8_t *buf, int size)
{
    Mpeg1Context *m = av->priv_data;
    MPVContext *s = &m->slice.c;
    GetBitContext gb;
    int ret = init_get_bits8(&gb, buf, size);
    if (ret < 0)
        return ret;
    uint64_t f[] = { s->pict_type, m->vbv_delay, s->full_pel[0], s->full_pel[1],
                     s->mpeg_f_code[0][0], s->mpeg_f_code[0][1], s->mpeg_f_code[1][0], s->mpeg_f_code[1][1] };
    uint64_t ref, issue;
    mpeg12_decoder_words(f, FF_ARRAY_ELEMS(f));
    if (!vive_mpeg12_picture_fields(MPEG12_BUFFER(&gb), MPEG12_EDIT(f),
                                    av->err_recognition & (AV_EF_BITSTREAM | AV_EF_COMPLIANT), &ref, &issue))
        return AVERROR_INVALIDDATA;
    mpeg12_decoder_words(f, FF_ARRAY_ELEMS(f));
    s->pict_type = f[0]; m->vbv_delay = f[1];
    s->full_pel[0] = f[2]; s->full_pel[1] = f[3];
    s->mpeg_f_code[0][0] = f[4]; s->mpeg_f_code[0][1] = f[5];
    s->mpeg_f_code[1][0] = f[6]; s->mpeg_f_code[1][1] = f[7];
    if (issue)
        return AVERROR_INVALIDDATA;
    if (av->debug & FF_DEBUG_PICT_INFO)
        av_log(av, AV_LOG_DEBUG, "vbv_delay %d, ref %d type:%d\n", m->vbv_delay, (int)ref, s->pict_type);
    return 0;
}

static void mpeg_decode_sequence_extension(Mpeg1Context *m, GetBitContext *gb)
{
    MPVContext *s = &m->slice.c;
    AVCodecContext *av = s->avctx;
    uint64_t f[11] = { s->width, s->height, m->bit_rate, av->rc_buffer_size };
    uint64_t end, chroma, marker;
    int begin = get_bits_count(gb);
    mpeg12_decoder_words(f, FF_ARRAY_ELEMS(f));
    if (!vive_mpeg12_sequence_ext(MPEG12_BUFFER(gb), MPEG12_EDIT(f), begin, av->flags & AV_CODEC_FLAG_LOW_DELAY,
                                  &end, &chroma, &marker))
        return;
    gb->index = end;
    mpeg12_decoder_words(f, FF_ARRAY_ELEMS(f));
    s->width = f[0]; s->height = f[1]; m->bit_rate = f[2]; av->rc_buffer_size = (int32_t)f[3];
    av->profile = f[4]; av->level = f[5]; s->progressive_sequence = f[6]; s->chroma_format = f[7];
    s->low_delay = f[8]; m->frame_rate_ext = (AVRational){ f[9], f[10] };
    if (chroma)
        av_log(av, AV_LOG_WARNING, "Chroma format invalid\n");
    if (marker)
        av_log(av, AV_LOG_INFO, "Marker bit missing at %d of %d after bit rate extension\n", begin + 27, gb->size_in_bits);
    s->codec_id = av->codec_id = AV_CODEC_ID_MPEG2VIDEO;
    if (av->debug & FF_DEBUG_PICT_INFO)
        av_log(av, AV_LOG_DEBUG, "profile: %d, level: %d ps: %d cf:%d vbv buffer: %d, bitrate:%"PRId64"\n",
               av->profile, av->level, s->progressive_sequence, s->chroma_format, av->rc_buffer_size, m->bit_rate);
}

static void mpeg_decode_sequence_display_extension(Mpeg1Context *m, GetBitContext *gb)
{
    AVCodecContext *c = m->slice.c.avctx;
    uint64_t end, p, t, space, w, h;
    if (!vive_mpeg12_sequence_display(MPEG12_BUFFER(gb), get_bits_count(gb), c->color_primaries, c->color_trc, c->colorspace,
                                      &end, &p, &t, &space, &w, &h))
        return;
    gb->index = end;
    c->color_primaries = p; c->color_trc = t; c->colorspace = space;
    m->pan_scan.width = w; m->pan_scan.height = h;
    if (c->debug & FF_DEBUG_PICT_INFO)
        av_log(c, AV_LOG_DEBUG, "sde w:%d, h:%d\n", (int)w / 16, (int)h / 16);
}

static void mpeg_decode_picture_display_extension(Mpeg1Context *m, GetBitContext *gb)
{
    MPVContext *s = &m->slice.c;
    uint64_t end;
    if (!vive_mpeg12_display_positions(MPEG12_BUFFER(gb), MPEG12_EDIT(m->pan_scan.position), get_bits_count(gb),
                                       s->progressive_sequence, s->repeat_first_field, s->top_field_first,
                                       s->picture_structure, HAVE_BIGENDIAN, &end))
        return;
    gb->index = end;
    if (s->avctx->debug & FF_DEBUG_PICT_INFO)
        av_log(s->avctx, AV_LOG_DEBUG, "pde (%"PRId16",%"PRId16") (%"PRId16",%"PRId16") (%"PRId16",%"PRId16")\n",
               m->pan_scan.position[0][0], m->pan_scan.position[0][1], m->pan_scan.position[1][0],
               m->pan_scan.position[1][1], m->pan_scan.position[2][0], m->pan_scan.position[2][1]);
}

static void mpeg_decode_quant_matrix_extension(MPVContext *s, GetBitContext *gb)
{
    uint64_t end, events[4];
    if (!vive_mpeg12_quant_extension(MPEG12_BUFFER(gb), MPEG12_MATRICES(s), MPEG12_IN(ff_zigzag_direct),
                                     MPEG12_IN(s->idsp.idct_permutation), get_bits_count(gb), HAVE_BIGENDIAN,
                                     &end, &events[0], &events[1], &events[2], &events[3]))
        return;
    gb->index = end;
    for (int i = 0; i < 4; i++)
        mpeg12_matrix_message(s->avctx, events[i]);
}

static int mpeg_decode_picture_coding_extension(Mpeg1Context *m, GetBitContext *gb)
{
    MPVContext *s = &m->slice.c;
    uint64_t f[16], end, missing, failed;
    if (!vive_mpeg12_picture_coding(MPEG12_BUFFER(gb), MPEG12_EDIT(f), MPEG12_EDIT(s->intra_scantable.permutated),
                                    MPEG12_IN(s->idsp.idct_permutation), MPEG12_IN(ff_zigzag_direct),
                                    (const uint8_t *)ff_alternate_vertical_scan, 64, get_bits_count(gb),
                                    s->pict_type, s->context_initialized, s->avctx->err_recognition & AV_EF_EXPLODE,
                                    &end, &missing, &failed))
        return AVERROR_INVALIDDATA;
    gb->index = end;
    mpeg12_decoder_words(f, failed ? 5 : FF_ARRAY_ELEMS(f));
    s->full_pel[0] = s->full_pel[1] = 0;
    s->mpeg_f_code[0][0] = f[0]; s->mpeg_f_code[0][1] = f[1];
    s->mpeg_f_code[1][0] = f[2]; s->mpeg_f_code[1][1] = f[3];
    if (missing)
        av_log(s->avctx, AV_LOG_ERROR, "Missing picture start code\n");
    if (failed)
        return AVERROR_INVALIDDATA;
    if (missing)
        av_log(s->avctx, AV_LOG_WARNING, "Guessing pict_type from mpeg_f_code\n");
    s->pict_type = f[4]; s->intra_dc_precision = f[5]; s->picture_structure = f[6]; s->top_field_first = f[7];
    s->frame_pred_frame_dct = f[8]; s->concealment_motion_vectors = f[9]; s->q_scale_type = f[10];
    s->intra_vlc_format = f[11]; s->alternate_scan = f[12]; s->repeat_first_field = f[13];
    s->chroma_420_type = f[14]; s->progressive_frame = f[15];
    return 0;
}

static int mpeg1_decode_sequence(AVCodecContext *av, const uint8_t *buf, int size)
{
    Mpeg1Context *m = av->priv_data;
    MPVContext *s = &m->slice.c;
    GetBitContext gb;
    int ret = init_get_bits8(&gb, buf, size);
    if (ret < 0)
        return ret;
    uint64_t f[] = { m->aspect_ratio_info, m->frame_rate_index, m->bit_rate, av->rc_buffer_size, s->width, s->height, s->low_delay };
    uint64_t flags, index, intra, inter, failed;
    mpeg12_decoder_words(f, FF_ARRAY_ELEMS(f));
    if (!vive_mpeg12_sequence_fields(MPEG12_BUFFER(&gb), MPEG12_EDIT(f), MPEG12_MATRICES(s), MPEG12_IN(ff_zigzag_direct),
                                     MPEG12_IN(s->idsp.idct_permutation), MPEG12_DEFAULTS,
                                     av->err_recognition & (AV_EF_BITSTREAM | AV_EF_COMPLIANT), av->flags & AV_CODEC_FLAG_LOW_DELAY,
                                     HAVE_BIGENDIAN, &flags, &index, &intra, &inter, &failed))
        return AVERROR_INVALIDDATA;
    mpeg12_decoder_words(f, FF_ARRAY_ELEMS(f));
    m->aspect_ratio_info = f[0]; m->frame_rate_index = f[1]; m->bit_rate = f[2]; av->rc_buffer_size = (int32_t)f[3];
    s->width = f[4]; s->height = f[5]; s->low_delay = f[6];
    if (flags & 1) av_log(av, AV_LOG_WARNING, "Invalid horizontal or vertical size value.\n");
    if (flags & 2) av_log(av, AV_LOG_ERROR, "aspect ratio has forbidden 0 value\n");
    if (flags & 4) av_log(av, AV_LOG_WARNING, "frame_rate_index %d is invalid\n", (int)index);
    if (flags & 8) av_log(av, AV_LOG_INFO, "Marker bit missing at 50 of %d in sequence header\n", gb.size_in_bits);
    mpeg12_matrix_message(av, intra);
    mpeg12_matrix_message(av, inter);
    if (flags & 16) av_log(av, AV_LOG_ERROR, "sequence header damaged\n");
    if (failed)
        return AVERROR_INVALIDDATA;
    s->progressive_sequence = s->progressive_frame = s->frame_pred_frame_dct = 1;
    s->picture_structure = PICT_FRAME; s->first_field = 0; s->chroma_format = CHROMA_420;
    s->codec_id = av->codec_id = AV_CODEC_ID_MPEG1VIDEO;
    if (av->debug & FF_DEBUG_PICT_INFO)
        av_log(av, AV_LOG_DEBUG, "vbv buffer: %d, bitrate:%"PRId64", aspect_ratio_info: %d \n",
               av->rc_buffer_size, m->bit_rate, m->aspect_ratio_info);
    return 0;
}

static int mpeg_decode_gop(AVCodecContext *av, const uint8_t *buf, int size)
{
    Mpeg1Context *m = av->priv_data;
    GetBitContext gb;
    int ret = init_get_bits8(&gb, buf, size);
    if (ret < 0)
        return ret;
    uint64_t tc, closed, broken;
    if (!vive_mpeg12_gop_fields(MPEG12_BUFFER(&gb), &tc, &closed, &broken))
        return AVERROR_INVALIDDATA;
    m->timecode_frame_start = tc; m->closed_gop = closed;
    if (av->debug & FF_DEBUG_PICT_INFO) {
        char text[AV_TIMECODE_STR_SIZE];
        av_timecode_make_mpeg_tc_string(text, tc);
        av_log(av, AV_LOG_DEBUG, "GOP (%s) closed_gop=%d broken_link=%d\n", text, (int)closed, (int)broken);
    }
    return 0;
}
