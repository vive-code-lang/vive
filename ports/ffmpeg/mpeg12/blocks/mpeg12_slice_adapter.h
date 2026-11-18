/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define S_READ(a) (const uint8_t *)(a), sizeof(a)
#define S_EDIT(a) (uint8_t *)(a), sizeof(a)
#define S_INPUT(s) (s)->gb.buffer, mpeg12_reader_storage(&(s)->gb)

static int mpeg12_open_slice(Mpeg12SliceContext *s, int row)
{
    MPVContext *c = &s->c;
    uint64_t pos, q, x, err;
    if (!vive_mpeg12_slice_open(S_INPUT(s), S_READ(ff_mbincr_vlc), s->gb.size_in_bits,
                                c->codec_id != AV_CODEC_ID_MPEG1VIDEO && c->mb_height > 2800 / 16,
                                c->q_scale_type, !row && c->codec_tag == MKTAG('S','L','I','F'),
                                c->mb_width, HAVE_BIGENDIAN, &pos, &q, &x, &err))
        return AVERROR_INVALIDDATA;
    s->gb.index = pos;
    c->qscale = q;
    if (err != 1 && err != 2)
        c->mb_x = x;
    switch (err) {
    case 0: return 0;
    case 1: av_log(c->avctx, AV_LOG_ERROR, "qscale == 0\n"); break;
    case 3: av_log(c->avctx, AV_LOG_ERROR, "first mb_incr damaged\n"); break;
    case 4: av_log(c->avctx, AV_LOG_ERROR, "initial skip overflow\n"); break;
    }
    return AVERROR_INVALIDDATA;
}

static void mpeg12_export_mvs(MPVContext *c)
{
    if (!c->cur_pic.motion_val[0])
        return;
    int stride = c->b8_stride;
    int xy = 2 * (c->mb_x + c->mb_y * stride);
    int ref = 4 * (c->mb_x + c->mb_y * c->mb_stride);
    for (int dir = 0; dir < 2; dir++)
        vive_mpeg12_export_motion(S_READ(c->mv), S_READ(c->field_select),
                                  (uint8_t *)(c->cur_pic.motion_val[dir] + xy),
                                  (stride + 2) * sizeof(*c->cur_pic.motion_val[dir]),
                                  (uint8_t *)(c->cur_pic.ref_index[dir] + ref), 4, stride, dir, c->mb_intra,
                                  c->pict_type, c->mv_type, c->picture_structure != PICT_FRAME, HAVE_BIGENDIAN);
}

static void mpeg12_prepare_predictors(Mpeg12SliceContext *s, int start)
{
    MPVContext *c = &s->c;
    uint64_t mode, dir;
    vive_mpeg12_slice_reset(S_EDIT(c->block_last_index), S_EDIT(s->last_dc), S_EDIT(c->mv),
                            S_EDIT(c->last_mv), S_EDIT(c->field_select), c->pict_type,
                            c->picture_structure, c->intra_dc_precision, c->mv_dir, start, HAVE_BIGENDIAN, &mode, &dir);
    if (!start) {
        c->mb_intra = 0;
        c->mv_type = mode;
        c->mv_dir = dir;
    }
}

static int mpeg12_finish_row(Mpeg12SliceContext *s, int skip)
{
    MPVContext *c = &s->c;
    AVCodecContext *av = c->avctx;
    uint64_t action, mark, head;
    if (!vive_mpeg12_slice_row(S_INPUT(s), get_bits_count(&s->gb), s->gb.size_in_bits,
                               c->mb_y, c->mb_height, c->height, c->progressive_sequence, (uint32_t)skip,
                               c->chroma_format, c->pict_type, av->profile, av->level, c->intra_dc_precision,
                               c->q_scale_type, c->alternate_scan, c->progressive_frame,
                               av->err_recognition & (AV_EF_BITSTREAM | AV_EF_AGGRESSIVE), &action, &mark, &head))
        return AVERROR_INVALIDDATA;
    if (mark & 1) av_log(av, AV_LOG_DEBUG, "Invalid MXF data found in video stream\n");
    if (mark & 2) av_log(av, AV_LOG_DEBUG, "skipping m704 alpha (unsupported)\n");
    if (action == 2) {
        av_log(av, AV_LOG_ERROR, "end mismatch left=%d %0X at %d %d\n",
               get_bits_left(&s->gb), (unsigned)head, c->mb_x, c->mb_y);
        return AVERROR_INVALIDDATA;
    }
    return action;
}

static int mpeg12_next_increment(Mpeg12SliceContext *s, int *skip_run)
{
    MPVContext *c = &s->c;
    uint64_t pos, run, action;
    if (!vive_mpeg12_slice_increment(S_INPUT(s), S_READ(ff_mbincr_vlc), get_bits_count(&s->gb),
                                     c->pict_type, HAVE_BIGENDIAN, &pos, &run, &action))
        return AVERROR_INVALIDDATA;
    s->gb.index = pos;
    *skip_run = run;
    switch (action) {
    case 0:
        if (run) mpeg12_prepare_predictors(s, 0);
        return 0;
    case 1: return 1;
    case 2: av_log(c->avctx, AV_LOG_ERROR, "mb incr damaged\n"); break;
    case 3: av_log(c->avctx, AV_LOG_ERROR, "slice mismatch\n"); break;
    case 4: av_log(c->avctx, AV_LOG_ERROR, "skipped MB in I-frame at %d %d\n", c->mb_x, c->mb_y); break;
    }
    return AVERROR_INVALIDDATA;
}
#undef S_INPUT
#undef S_READ
#undef S_EDIT

static int mpeg_decode_slice(Mpeg12SliceContext *const s, int mb_y,
                             const uint8_t **buf, int buf_size)
{
    AVCodecContext *avctx = s->c.avctx;
    const int lowres      = s->c.avctx->lowres;
    const int field_pic   = s->c.picture_structure != PICT_FRAME;
    int ret;

    s->c.resync_mb_x =
    s->c.resync_mb_y = -1;

    av_assert0(mb_y < s->c.mb_height);

    ret = init_get_bits8(&s->gb, *buf, buf_size);
    if (ret < 0)
        return ret;

    s->c.interlaced_dct = 0;
    ret = mpeg12_open_slice(s, mb_y);
    if (ret < 0)
        return ret;

    if (avctx->hwaccel) {
        const uint8_t *buf_end, *buf_start = *buf - 4; /* include start_code */
        uint32_t start_code = -1;
        buf_end = avpriv_find_start_code(buf_start + 2, *buf + buf_size, &start_code);
        if (buf_end < *buf + buf_size)
            buf_end -= 4;
        s->c.mb_y = mb_y;
        if (FF_HW_CALL(avctx, decode_slice, buf_start, buf_end - buf_start) < 0)
            return DECODE_SLICE_ERROR;
        *buf = buf_end;
        return DECODE_SLICE_OK;
    }

    s->c.resync_mb_x = s->c.mb_x;
    s->c.resync_mb_y = s->c.mb_y = mb_y;
    ff_init_block_index(&s->c);

    if (s->c.mb_y == 0 && s->c.mb_x == 0 && (s->c.first_field || s->c.picture_structure == PICT_FRAME)) {
        if (s->c.avctx->debug & FF_DEBUG_PICT_INFO) {
            av_log(s->c.avctx, AV_LOG_DEBUG,
                   "qp:%d fc:%2d%2d%2d%2d %c %s %s %s %s dc:%d pstruct:%d fdct:%d cmv:%d qtype:%d ivlc:%d rff:%d %s\n",
                   s->c.qscale,
                   s->c.mpeg_f_code[0][0], s->c.mpeg_f_code[0][1],
                   s->c.mpeg_f_code[1][0], s->c.mpeg_f_code[1][1],
                   s->c.pict_type  == AV_PICTURE_TYPE_I ? 'I' :
                   (s->c.pict_type == AV_PICTURE_TYPE_P ? 'P' :
                   (s->c.pict_type == AV_PICTURE_TYPE_B ? 'B' : 'S')),
                   s->c.progressive_sequence ? "ps"  : "",
                   s->c.progressive_frame    ? "pf"  : "",
                   s->c.alternate_scan       ? "alt" : "",
                   s->c.top_field_first      ? "top" : "",
                   s->c.intra_dc_precision, s->c.picture_structure,
                   s->c.frame_pred_frame_dct, s->c.concealment_motion_vectors,
                   s->c.q_scale_type, s->c.intra_vlc_format,
                   s->c.repeat_first_field, s->c.chroma_420_type ? "420" : "");
        }
    }

    mpeg12_prepare_predictors(s, 1);

    for (int mb_skip_run = 0;;) {
        ret = mpeg_decode_mb(s, &mb_skip_run);
        if (ret < 0)
            return ret;

        mpeg12_export_mvs(&s->c);
        s->c.dest[0] += 16 >> lowres;
        s->c.dest[1] +=(16 >> lowres) >> s->c.chroma_x_shift;
        s->c.dest[2] +=(16 >> lowres) >> s->c.chroma_x_shift;

        ff_mpv_reconstruct_mb(&s->c, s->block);

        if (++s->c.mb_x >= s->c.mb_width) {
            const int mb_size = 16 >> s->c.avctx->lowres;

            ff_mpeg_draw_horiz_band(&s->c, mb_size * (s->c.mb_y >> field_pic), mb_size);

            s->c.mb_x  = 0;
            s->c.mb_y += 1 << field_pic;

            ret = mpeg12_finish_row(s, mb_skip_run);
            if (ret < 0)
                return ret;
            if (ret)
                goto eos;
            ff_init_block_index(&s->c);
        }

        /* skip mb handling */
        if (mb_skip_run == -1) {
            ret = mpeg12_next_increment(s, &mb_skip_run);
            if (ret < 0)
                return ret;
            if (ret)
                goto eos;
        }
    }
eos: // end of slice
    if (get_bits_left(&s->gb) < 0) {
        av_log(s->c.avctx, AV_LOG_ERROR, "overread %d\n", -get_bits_left(&s->gb));
        return AVERROR_INVALIDDATA;
    }
    *buf += (get_bits_count(&s->gb) - 1) / 8;
    ff_dlog(s->c.avctx, "Slice start:%d %d  end:%d %d\n", s->c.resync_mb_x, s->c.resync_mb_y, s->c.mb_x, s->c.mb_y);
    return 0;
}
