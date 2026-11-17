/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_MPEG12_ENCODER_LOCAL
#include VIVE_MPEG12_ENCODER_LOCAL
#else
#include "vive_mpeg12_encoder.h"
#endif

#include "libavutil/bswap.h"

#if !defined(VIVE_MPEG12_RATES_ONLY) && (CONFIG_MPEG1VIDEO_ENCODER || CONFIG_MPEG2VIDEO_ENCODER)
static void mpeg12_publish_writer(PutBitContext *pb, uint64_t used, uint64_t cache,
                                  uint64_t left, uint64_t overflow)
{
    pb->buf_ptr += used;
    pb->bit_buf = cache;
    pb->bit_left = left;
    while (overflow--) {
        av_log(NULL, AV_LOG_ERROR, "Internal error, put_bits buffer too small\n");
        av_assert2(0);
    }
}

static void mpeg12_pack_fields(uint64_t *fields, size_t n)
{
    for (size_t i = 0; i < n; i++)
        fields[i] = av_le2ne64(fields[i]);
}

void ff_mpeg1_encode_slice_header(MPVEncContext *const s)
{
    PutBitContext *pb = &s->pb;
    uint64_t used, cache, left, excess;
    if (vive_mpeg12_write_slice(pb->buf_ptr, pb->buf_end - pb->buf_ptr, pb->bit_buf, pb->bit_left, BUF_BITS,
                                s->c.codec_id == AV_CODEC_ID_MPEG2VIDEO, s->c.height, s->c.mb_y, s->c.qscale,
                                &used, &cache, &left, &excess))
        mpeg12_publish_writer(pb, used, cache, left, excess);
}

static int mpeg12_sequence(MPEG12EncContext *m)
{
    MPVEncContext *s = &m->mpeg.s;
    MPVContext *c = &s->c;
    const AVCodecContext *av = c->avctx;
    const AVFrame *frame = c->cur_pic.ptr->f;
    const AVFrameSideData *data = av_frame_get_side_data(frame, AV_FRAME_DATA_PANSCAN);
    const AVPanScan *pan = data ? (const AVPanScan *)data->data : NULL;
    AVRational fps = ff_mpeg12_frame_rate_tab[m->frame_rate_index];
    PutBitContext *pb = &s->pb;
    uint64_t used, cache, left, excess, gop;
    uint64_t fields[] = {
        !!(frame->flags & AV_FRAME_FLAG_KEY), c->codec_id == AV_CODEC_ID_MPEG2VIDEO, c->width, c->height,
        av->sample_aspect_ratio.num, av->sample_aspect_ratio.den, m->frame_rate_index, fps.num,
        fps.den, av->rc_max_rate, av->rc_buffer_size, m->mpeg.bit_rate, c->mb_width, c->mb_height,
        av->me_range, av->profile, av->level, c->progressive_sequence, c->chroma_format, c->low_delay,
        m->frame_rate_ext.num, m->frame_rate_ext.den, m->video_format, m->seq_disp_ext,
        pan ? pan->width : 0, pan ? pan->height : 0, av->color_primaries, av->color_trc, av->colorspace,
        !!(av->flags & AV_CODEC_FLAG_CLOSED_GOP), m->mpeg.intra_only, m->drop_frame_timecode,
        c->cur_pic.ptr->coded_picture_number, m->timecode_frame_start, m->gop_picture_number,
    };
    mpeg12_pack_fields(fields, FF_ARRAY_ELEMS(fields));
    if (!vive_mpeg12_write_sequence(pb->buf_ptr, pb->buf_end - pb->buf_ptr, (const uint8_t *)fields, sizeof(fields),
                                    (const uint8_t *)ff_mpeg1_aspect, sizeof(ff_mpeg1_aspect),
                                    (const uint8_t *)ff_mpeg2_aspect, sizeof(ff_mpeg2_aspect),
                                    (const uint8_t *)av->intra_matrix, av->intra_matrix ? 128 : 0,
                                    (const uint8_t *)av->inter_matrix, av->inter_matrix ? 128 : 0,
                                    ff_zigzag_direct, sizeof(ff_zigzag_direct), pb->bit_buf, pb->bit_left, BUF_BITS,
                                    HAVE_BIGENDIAN, &used, &cache, &left, &excess, &gop))
        return AVERROR_INVALIDDATA;
    mpeg12_publish_writer(pb, used, cache, left, excess);
    m->gop_picture_number = (int)gop;
    return 0;
}

static int mpeg1_encode_picture_header(MPVMainEncContext *const main)
{
    MPEG12EncContext *m = (MPEG12EncContext *)main;
    MPVEncContext *s = &main->s;
    MPVContext *c = &s->c;
    const AVFrame *frame = c->cur_pic.ptr->f;
    const AVFrameSideData *stereo = av_frame_get_side_data(frame, AV_FRAME_DATA_STEREO3D);
    const AVFrameSideData *cc = CONFIG_MPEG2VIDEO_ENCODER && m->a53_cc ?
                                av_frame_get_side_data(frame, AV_FRAME_DATA_A53_CC) : NULL;
    PutBitContext *pb = &s->pb;
    uint64_t used, cache, left, excess, vbv, pred, progressive, bad_cc;
    int ret = mpeg12_sequence(m);
    if (ret < 0)
        return ret;
    uint64_t fields[] = {
        s->picture_number, m->gop_picture_number, c->pict_type, c->codec_id == AV_CODEC_ID_MPEG2VIDEO,
        s->f_code, s->b_code, c->intra_dc_precision, c->picture_structure, c->progressive_sequence,
        !!(frame->flags & AV_FRAME_FLAG_TOP_FIELD_FIRST), c->concealment_motion_vectors, c->q_scale_type,
        c->intra_vlc_format, c->alternate_scan, c->repeat_first_field, c->chroma_format, m->scan_offset,
        stereo ? (uint64_t)((const AVStereo3D *)stereo->data)->type : UINT64_MAX,
        !!cc, c->height, c->qscale, c->progressive_frame,
    };
    mpeg12_pack_fields(fields, FF_ARRAY_ELEMS(fields));
    if (!vive_mpeg12_write_picture(pb->buf_ptr, pb->buf_end - pb->buf_ptr, (const uint8_t *)fields, sizeof(fields),
                                   cc ? cc->data : NULL, cc ? cc->size : 0, pb->bit_buf, pb->bit_left, BUF_BITS,
                                   pb->buf_ptr - pb->buf, &used, &cache, &left, &excess, &vbv, &pred, &progressive, &bad_cc))
        return AVERROR_INVALIDDATA;
    mpeg12_publish_writer(pb, used, cache, left, excess);
    main->vbv_delay_pos = vbv;
    c->frame_pred_frame_dct = pred;
    c->progressive_frame = progressive;
    c->mb_y = 0;
    if (bad_cc)
        av_log(c->avctx, AV_LOG_WARNING, "Closed Caption size (%zu) can not exceed 93 bytes and must be a multiple of 3\n", cc->size);
    return 0;
}

static void mpeg12_encode_mb(MPVEncContext *const s, int16_t block[][64], int motion_x, int motion_y)
{
    MPVContext *c = &s->c;
    PutBitContext *pb = &s->pb;
    int count = c->chroma_format == CHROMA_420 ? 6 : 8;
    uint64_t f[] = {
        c->mb_x, c->mb_y, c->mb_width, c->end_mb_y, c->resync_mb_x, c->resync_mb_y, c->pict_type, c->mb_intra,
        c->mv_type, c->frame_pred_frame_dct, c->interlaced_dct, c->mv_dir, s->last_mv_dir, motion_x, motion_y,
        c->codec_id == AV_CODEC_ID_MPEG1VIDEO && count == 6,
        count, c->qscale, s->dquant, s->mb_skip_run, s->last_bits, put_bits_count(pb), s->f_code, s->b_code,
        c->intra_dc_precision,
    };
    uint64_t used, cache, left, excess;
    mpeg12_pack_fields(f, FF_ARRAY_ELEMS(f));
    if (!vive_mpeg12_mb_header(pb->buf_ptr, pb->buf_end - pb->buf_ptr, (uint8_t *)f, sizeof(f),
                               (const uint8_t *)c->block_last_index, sizeof(c->block_last_index),
                               (const uint8_t *)c->mv, sizeof(c->mv), (const uint8_t *)c->field_select, sizeof(c->field_select),
                               (uint8_t *)c->last_mv, sizeof(c->last_mv), (uint8_t *)s->last_dc, sizeof(s->last_dc),
                               (const uint8_t *)ff_mpeg12_mbAddrIncrTable, sizeof(ff_mpeg12_mbAddrIncrTable),
                               (const uint8_t *)ff_mpeg12_mbMotionVectorTable, sizeof(ff_mpeg12_mbMotionVectorTable),
                               (const uint8_t *)ff_mpeg12_mbPatTable, sizeof(ff_mpeg12_mbPatTable),
                               pb->bit_buf, pb->bit_left, BUF_BITS, HAVE_BIGENDIAN, &used, &cache, &left, &excess))
        return;
    mpeg12_publish_writer(pb, used, cache, left, excess);
    for (int i = 0; i < 8; i++)
        f[i] = av_le2ne64(f[i]);
    c->qscale = (int)f[2];
    s->mb_skip_run = (int)f[3];
    s->last_bits = (int)f[4];
    s->misc_bits += (int)f[5];
    s->mv_bits += (int)f[6];
    s->i_count += (int)f[7];
    if (f[1])
        return;
    const uint16_t (*vlc)[2] = c->mb_intra && c->intra_vlc_format ? ff_mpeg2_vlc_table : ff_mpeg1_vlc_table;
    if (!vive_mpeg12_mb_texture(pb->buf_ptr, pb->buf_end - pb->buf_ptr, (const uint8_t *)block, count * sizeof(*block),
                                (const uint8_t *)c->block_last_index, sizeof(c->block_last_index), c->intra_scantable.permutated, 64,
                                (const uint8_t *)vlc, sizeof(ff_mpeg1_vlc_table), mpeg12_max_level, sizeof(mpeg12_max_level),
                                mpeg12_index_run, sizeof(mpeg12_index_run), ff_mpeg12_vlc_dc_lum_bits, sizeof(ff_mpeg12_vlc_dc_lum_bits),
                                (const uint8_t *)ff_mpeg12_vlc_dc_lum_code, sizeof(ff_mpeg12_vlc_dc_lum_code),
                                ff_mpeg12_vlc_dc_chroma_bits, sizeof(ff_mpeg12_vlc_dc_chroma_bits),
                                (const uint8_t *)ff_mpeg12_vlc_dc_chroma_code, sizeof(ff_mpeg12_vlc_dc_chroma_code),
                                (uint8_t *)s->last_dc, sizeof(s->last_dc), pb->bit_buf, pb->bit_left, BUF_BITS,
                                count, f[0], c->mb_intra, c->codec_id == AV_CODEC_ID_MPEG2VIDEO, HAVE_BIGENDIAN,
                                &used, &cache, &left, &excess))
        return;
    mpeg12_publish_writer(pb, used, cache, left, excess);
    if (c->mb_intra)
        s->i_tex_bits += get_bits_diff(s);
    else
        s->p_tex_bits += get_bits_diff(s);
}
#endif
