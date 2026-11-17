/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_MPEG12_BLOCKS_LOCAL
#include VIVE_MPEG12_BLOCKS_LOCAL
#else
#include "vive_mpeg12_blocks.h"
#endif

#ifndef VIVE_MPEG12_STREAM_ONLY
static inline size_t mpeg12_reader_storage(const GetBitContext *gb)
{
    return ((unsigned)gb->size_in_bits + 7) / 8 + AV_INPUT_BUFFER_PADDING_SIZE;
}

static int mpeg12_coefficients(GetBitContext *gb, const uint16_t *matrix, const uint8_t *scan,
                               int16_t *block, int component, int *dc, int qscale, int precision,
                               int intra, int mpeg2, int alternate, int *last)
{
    const RL_VLC_ELEM *rl = alternate ? ff_mpeg2_rl_vlc : ff_mpeg1_rl_vlc;
    const VLCElem *book = component ? ff_dc_chroma_vlc : ff_dc_lum_vlc;
    uint64_t finish, predictor, index, damaged;
    if (!vive_mpeg12_decode_block(gb->buffer, mpeg12_reader_storage(gb), (const uint8_t *)rl,
                                  alternate ? sizeof(ff_mpeg2_rl_vlc) : sizeof(ff_mpeg1_rl_vlc),
                                  (const uint8_t *)book, component ? sizeof(ff_dc_chroma_vlc) : sizeof(ff_dc_lum_vlc),
                                  scan, 64, (const uint8_t *)matrix, 64 * sizeof(*matrix),
                                  (uint8_t *)block, 64 * sizeof(*block), get_bits_count(gb), intra ? *dc : 0,
                                  qscale, precision, intra, mpeg2, HAVE_BIGENDIAN, &finish, &predictor, &index, &damaged))
        return AVERROR_INVALIDDATA;
    gb->index = finish;
    if (intra)
        *dc = (int32_t)predictor;
    if (damaged)
        return AVERROR_INVALIDDATA;
    if (last)
        *last = (int)index;
    return 0;
}

#ifdef VIVE_MPEG12_SLICE
#include "libavutil/bswap.h"

#define MPEG12_READ(a) (const uint8_t *)(a), sizeof(a)
#define MPEG12_MUT(a) (uint8_t *)(a), sizeof(a)
#define MPEG12_PACKET(s) (s)->gb.buffer, mpeg12_reader_storage(&(s)->gb)

static int mpeg12_mb_error(MPVContext *s, unsigned issue, int cbp)
{
    if (issue == 1) {
        av_log(s->avctx, AV_LOG_ERROR, "skip with previntra\n");
    } else if (issue <= 4) {
        av_log(s->avctx, AV_LOG_ERROR, "Invalid mb type in %c-frame at %d %d\n", "IPB"[issue-2], s->mb_x, s->mb_y);
    } else if (issue == 5) {
        av_log(s->avctx, AV_LOG_ERROR, "00 motion_type at %d %d\n", s->mb_x, s->mb_y);
    } else if (issue == 6) {
        av_log(s->avctx, AV_LOG_ERROR, "MT_DMV in progressive_sequence\n");
    } else {
        av_log(s->avctx, AV_LOG_ERROR, "invalid cbp %d at %d %d\n", cbp, s->mb_x, s->mb_y);
    }
    return AVERROR_INVALIDDATA;
}

static int mpeg_decode_mb(Mpeg12SliceContext *const s, int *skip_run)
{
    MPVContext *c = &s->c;
    int cell = c->mb_x + c->mb_y * c->mb_stride, prev_type = 0;
    int mpeg2 = c->codec_id == AV_CODEC_ID_MPEG2VIDEO;
    if (*skip_run && c->pict_type != AV_PICTURE_TYPE_P) {
        int previous = c->mb_x ? cell - 1 : cell + c->mb_width - c->mb_stride - 1;
        prev_type = c->cur_pic.mb_type[previous];
    }
    uint64_t f[] = { c->pict_type, *skip_run, (uint32_t)prev_type, c->picture_structure, c->frame_pred_frame_dct,
                     c->interlaced_dct, c->qscale, c->q_scale_type, c->concealment_motion_vectors,
                     c->chroma_format, c->chroma_y_shift, c->progressive_sequence, c->top_field_first,
                     c->mv_dir, c->mv_type, c->mb_intra, c->mb_skipped, c->intra_dc_precision, mpeg2 };
    uint64_t finish, issue;
    for (int i = 0; i < FF_ARRAY_ELEMS(f); i++)
        f[i] = av_le2ne64(f[i]);
    if (!vive_mpeg12_decode_mb(MPEG12_PACKET(s), MPEG12_READ(ff_mb_ptype_vlc), MPEG12_READ(ff_mb_btype_vlc),
                               MPEG12_READ(ff_mb_pat_vlc), MPEG12_READ(ff_mv_vlc), MPEG12_READ(c->mpeg_f_code),
                               MPEG12_READ(c->full_pel), MPEG12_MUT(f), MPEG12_MUT(c->mv), MPEG12_MUT(c->last_mv),
                               MPEG12_MUT(c->field_select), MPEG12_MUT(s->last_dc), MPEG12_MUT(c->block_last_index),
                               MPEG12_MUT(s->block), get_bits_count(&s->gb), HAVE_BIGENDIAN, &finish, &issue))
        return AVERROR_INVALIDDATA;
    s->gb.index = finish;
    for (int i = 0; i < 11; i++)
        f[i] = av_le2ne64(f[i]);
    *skip_run = (int32_t)f[0]; c->mb_skipped = f[1]; c->interlaced_dct = f[2]; c->qscale = f[3];
    c->mv_dir = f[4]; c->mv_type = f[5]; c->mb_intra = f[6];
    if (f[10])
        av_log(c->avctx, AV_LOG_INFO, "Marker bit missing at %d of %d after concealment_motion_vectors\n",
               (int)f[10] - 1, s->gb.size_in_bits);
    if (issue)
        return mpeg12_mb_error(c, issue, (int32_t)f[8]);
    if (f[9]) {
        const int alt = mpeg2 && c->mb_intra && c->intra_vlc_format;
        const RL_VLC_ELEM *rl = alt ? ff_mpeg2_rl_vlc : ff_mpeg1_rl_vlc;
        const uint16_t *l = c->mb_intra ? c->intra_matrix : c->inter_matrix;
        const uint16_t *ch = mpeg2 ? (c->mb_intra ? c->chroma_intra_matrix : c->chroma_inter_matrix) : l;
        uint64_t damaged;
        if (!vive_mpeg12_decode_texture(MPEG12_PACKET(s), (const uint8_t *)rl,
                                        alt ? sizeof(ff_mpeg2_rl_vlc) : sizeof(ff_mpeg1_rl_vlc),
                                        MPEG12_READ(ff_dc_lum_vlc), MPEG12_READ(ff_dc_chroma_vlc),
                                        MPEG12_READ(c->intra_scantable.permutated), (const uint8_t *)l, 128,
                                        (const uint8_t *)ch, 128, MPEG12_MUT(s->block), MPEG12_MUT(c->block_last_index),
                                        MPEG12_MUT(s->last_dc), get_bits_count(&s->gb), c->qscale, c->intra_dc_precision,
                                        c->mb_intra, mpeg2, f[9], f[8], HAVE_BIGENDIAN, &finish, &damaged))
            return AVERROR_INVALIDDATA;
        s->gb.index = finish;
        if (damaged) {
            av_log(c->avctx, AV_LOG_ERROR, "ac-tex damaged at %d %d\n", c->mb_x, c->mb_y);
            return AVERROR_INVALIDDATA;
        }
    }
    c->cur_pic.mb_type[cell] = (uint32_t)f[7];
    return 0;
}
#undef MPEG12_MUT
#undef MPEG12_READ
#undef MPEG12_PACKET
#endif

#endif
