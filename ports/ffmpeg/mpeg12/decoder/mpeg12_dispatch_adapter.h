/* SPDX-License-Identifier: LGPL-2.1-or-later */
enum Mpeg12Chunk {
    MPEG12_IGNORE, MPEG12_END, MPEG12_SEQUENCE, MPEG12_PICTURE, MPEG12_SEQUENCE_EXT,
    MPEG12_SEQUENCE_DISPLAY, MPEG12_MATRIX, MPEG12_PICTURE_DISPLAY, MPEG12_PICTURE_EXT,
    MPEG12_USER_DATA, MPEG12_GOP, MPEG12_SLICE
};

static void mpeg12_chunk_log(AVCodecContext *av, const MPVContext *c, int reason, int last)
{
    switch (reason) {
    case 1: av_log(av, AV_LOG_ERROR, "ignoring SEQ_START_CODE after %X\n", last); break;
    case 2: av_log(av, AV_LOG_WARNING, "ignoring extra picture following a frame-picture\n"); break;
    case 3: av_log(av, AV_LOG_WARNING, "ignoring picture start code in AVmp extradata\n"); break;
    case 4: av_log(av, AV_LOG_ERROR, "Invalid frame dimensions %dx%d.\n", c->width, c->height); break;
    case 5: av_log(av, AV_LOG_ERROR, "ignoring pic after %X\n", last); break;
    case 6: av_log(av, AV_LOG_ERROR, "ignoring seq ext after %X\n", last); break;
    case 7: av_log(av, AV_LOG_ERROR, "ignoring pic cod ext after %X\n", last); break;
    case 8: av_log(av, AV_LOG_ERROR, "ignoring GOP_START_CODE after %X\n", last); break;
    }
}

static int mpeg12_dispatch_slice(AVCodecContext *av, Mpeg1Context *s, const uint8_t *buf, int size,
                                 const uint8_t **cursor, int input, unsigned code, int *last, int *skip)
{
    MPVContext *c = &s->slice.c;
    const int old_structure = c->picture_structure;
    uint64_t f[] = {c->progressive_sequence, c->progressive_frame, old_structure, c->frame_pred_frame_dct,
                    c->first_field, c->v_edge_pos, c->mb_height, s->sync, c->pict_type, s->closed_gop,
                    !!c->last_pic.ptr, !!c->next_pic.ptr, av->flags2 & AV_CODEC_FLAG2_SHOW_ALL, av->skip_frame,
                    c->context_initialized, av->skip_top, av->skip_bottom };
    uint64_t row, warnings, status;
    mpeg12_decoder_words(f, FF_ARRAY_ELEMS(f));
    if (!vive_mpeg12_slice_admit(MPEG12_EDIT(f), code, **cursor, input, *last == PICTURE_START_CODE,
                                 c->codec_id == AV_CODEC_ID_MPEG1VIDEO, c->codec_id == AV_CODEC_ID_MPEG2VIDEO,
                                 &row, &warnings, &status))
        return AVERROR_INVALIDDATA;
    mpeg12_decoder_words(f, 5);
    c->progressive_frame = f[0]; c->picture_structure = f[1]; c->first_field = f[2];
    c->v_edge_pos = f[3]; s->sync = f[4];
    if (warnings & 1) av_log(av, AV_LOG_ERROR, "interlaced frame in progressive sequence, ignoring\n");
    if (warnings & 2) av_log(av, AV_LOG_ERROR, "picture_structure %d invalid, ignoring\n", old_structure);
    if (warnings & 4) av_log(av, AV_LOG_WARNING, "invalid frame_pred_frame_dct\n");
    if (warnings & 8) memset(c->mbskip_table, 0, c->mb_stride * c->mb_height);
    *last = SLICE_MIN_START_CODE;
    switch (status) {
    case 0: return 0;
    case 2: av_log(av, AV_LOG_ERROR, "slice too small\n"); return AVERROR_INVALIDDATA;
    case 3: av_log(av, AV_LOG_ERROR, "slice below image (%d >= %d)\n", (int)row, c->mb_height); return AVERROR_INVALIDDATA;
    case 4: av_log(av, AV_LOG_DEBUG, "Skipping B slice due to open GOP\n"); *skip = 1; return 0;
    case 5: av_log(av, AV_LOG_DEBUG, "Skipping P slice due to !sync\n"); *skip = 1; return 0;
    case 6: *skip = 1; return 0;
    case 7:
        av_log(av, AV_LOG_ERROR, "Missing picture start code\n");
        return av->err_recognition & AV_EF_EXPLODE ? AVERROR_INVALIDDATA : 0;
    }

    int ret;
    if (s->first_slice) {
        s->first_slice = *skip = 0;
        if ((ret = mpeg_field_start(s, buf, size)) < 0)
            return ret;
    }
    if (!c->cur_pic.ptr) {
        av_log(av, AV_LOG_ERROR, "current_picture not initialized\n");
        return AVERROR_INVALIDDATA;
    }
    if (HAVE_THREADS && (av->active_thread_type & FF_THREAD_SLICE) && !av->hwaccel) {
        int threshold = (c->mb_height * s->slice_count + c->slice_context_count / 2) / c->slice_context_count;
        if (threshold <= row) {
            Mpeg12SliceContext *worker = c->mpeg12_contexts[s->slice_count];
            worker->c.start_mb_y = row;
            worker->c.end_mb_y = c->mb_height;
            if (s->slice_count) {
                c->thread_context[s->slice_count - 1]->end_mb_y = row;
                if ((ret = ff_update_duplicate_context(&worker->c, c)) < 0)
                    return ret;
            }
            if ((ret = init_get_bits8(&worker->gb, *cursor, input)) < 0)
                return ret;
            s->slice_count++;
        }
        *cursor += 2;
        return 0;
    }
    ret = mpeg_decode_slice(&s->slice, row, cursor, input);
    emms_c();
    if (ret < 0) {
        if (av->err_recognition & AV_EF_EXPLODE)
            return ret;
        if (c->resync_mb_x >= 0 && c->resync_mb_y >= 0)
            ff_er_add_slice(&c->er, c->resync_mb_x, c->resync_mb_y,
                            c->mb_x, c->mb_y, ER_AC_ERROR | ER_DC_ERROR | ER_MV_ERROR);
    } else {
        ff_er_add_slice(&c->er, c->resync_mb_x, c->resync_mb_y,
                        c->mb_x - 1, c->mb_y, ER_AC_END | ER_DC_END | ER_MV_END);
    }
    return 0;
}

static int decode_chunks(AVCodecContext *av, AVFrame *picture, int *got, const uint8_t *buf, int size)
{
    Mpeg1Context *s = av->priv_data;
    MPVContext *c = &s->slice.c;
    int last = 0, skip = 0, ret;
    uint64_t pos = 0, seen = 0;
    for (;;) {
        uint64_t end, code, op, reason, fatal, marked, prepare;
        GetBitContext gb;
        if (!vive_mpeg12_chunk(buf, (size_t)size + AV_INPUT_BUFFER_PADDING_SIZE, pos, size, last, seen,
                               c->picture_structure, buf == av->extradata && av->codec_tag == MKTAG('A','V','m','p'),
                               c->width, c->height, av->err_recognition & AV_EF_EXPLODE,
                               &end, &code, &op, &reason, &fatal, &marked, &prepare))
            return AVERROR_INVALIDDATA;
        seen = marked;
        pos = end;
        if (op == MPEG12_END) {
            if (!skip) {
                mpeg12_execute_slice_threads(av, s);
                if ((ret = slice_end(av, picture, got)) < 0)
                    return ret;
            }
            c->pict_type = 0;
            if ((av->err_recognition & AV_EF_EXPLODE) && c->er.error_count)
                return AVERROR_INVALIDDATA;
            return pos;
        }
        const uint8_t *p = buf + pos;
        int input = size - pos;
        if (av->debug & FF_DEBUG_STARTCODE)
            av_log(av, AV_LOG_DEBUG, "%3X at %td left %d\n", (unsigned)code, p - buf, input);
        if (code == EXT_START_CODE) {
            if ((ret = init_get_bits8(&gb, p, input)) < 0)
                return ret;
            skip_bits(&gb, 4);
        }
        if (prepare) {
            if (s->tmpgexs) { c->intra_dc_precision = 3; c->intra_matrix[0] = 1; }
            if (s->slice_count) {
                mpeg12_execute_slice_threads(av, s);
                s->slice_count = 0;
            }
        }
        if (reason) {
            mpeg12_chunk_log(av, c, reason, last);
            if (fatal)
                return AVERROR_INVALIDDATA;
            continue;
        }
        switch (op) {
        case MPEG12_SEQUENCE:
            mpeg1_decode_sequence(av, p, input);
            if (buf != av->extradata) s->sync = 1;
            break;
        case MPEG12_PICTURE:
            if ((ret = mpeg_decode_postinit(av)) < 0) {
                av_log(av, AV_LOG_ERROR, "mpeg_decode_postinit() failure\n");
                return ret;
            }
            if (mpeg1_decode_picture(av, p, input) < 0)
                c->pict_type = 0;
            s->first_slice = 1;
            last = PICTURE_START_CODE;
            break;
        case MPEG12_SEQUENCE_EXT: mpeg_decode_sequence_extension(s, &gb); break;
        case MPEG12_SEQUENCE_DISPLAY: mpeg_decode_sequence_display_extension(s, &gb); break;
        case MPEG12_MATRIX: mpeg_decode_quant_matrix_extension(c, &gb); break;
        case MPEG12_PICTURE_DISPLAY: mpeg_decode_picture_display_extension(s, &gb); break;
        case MPEG12_PICTURE_EXT:
            if ((ret = mpeg_decode_picture_coding_extension(s, &gb)) < 0) return ret;
            break;
        case MPEG12_USER_DATA: mpeg_decode_user_data(av, p, input); break;
        case MPEG12_GOP:
            c->first_field = 0;
            if ((ret = mpeg_decode_gop(av, p, input)) < 0) return ret;
            s->sync = 1;
            break;
        case MPEG12_SLICE:
            if ((ret = mpeg12_dispatch_slice(av, s, buf, size, &p, input, code, &last, &skip)) < 0) return ret;
            pos = p - buf;
            break;
        }
    }
}
