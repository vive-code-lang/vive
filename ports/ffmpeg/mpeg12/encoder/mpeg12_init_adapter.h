/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int mpeg12_option_error(AVCodecContext *c, unsigned issue, int maximum)
{
    switch (issue) {
    case 1:
        av_log(c, AV_LOG_ERROR, "%s does not support resolutions above %dx%d\n",
               CONFIG_SMALL ? c->codec->name : c->codec->long_name, maximum, maximum);
        break;
    case 2: av_log(c, AV_LOG_ERROR, "Width / Height is invalid for MPEG2\n"); break;
    case 3:
        av_log(c, AV_LOG_ERROR, "Width or Height are not allowed to be multiples of 4096\n"
                                "add '-strict %d' if you want to use them anyway.\n", FF_COMPLIANCE_UNOFFICIAL);
        break;
    case 4:
        av_log(c, AV_LOG_ERROR, "non linear quant only supports qmax <= 28 currently\n");
        return AVERROR_PATCHWELCOME;
    case 5: av_log(c, AV_LOG_ERROR, "Set profile and level\n"); break;
    case 6: av_log(c, AV_LOG_ERROR, "Only High(1) and 4:2:2(0) profiles support 4:2:2 color sampling\n"); break;
    case 7:
        av_log(c, AV_LOG_ERROR, "intra dc precision must be positive, note some applications use"
                                " 0 and some 8 as base meaning 8bit, the value must not be smaller than that\n");
        break;
    case 8: av_log(c, AV_LOG_ERROR, "intra dc precision too large\n"); break;
    }
    return AVERROR(EINVAL);
}

static av_cold int encode_init(AVCodecContext *av)
{
    static AVOnce once = AV_ONCE_INIT;
    MPEG12EncContext *mpeg = av->priv_data;
    MPVMainEncContext *m = &mpeg->mpeg;
    MPVEncContext *s = &m->s;
    MPVContext *c = &s->c;
    int mpeg2 = av->codec_id == AV_CODEC_ID_MPEG2VIDEO, legacy_dc = 0;
    uint64_t issue, maximum, profile, level, precision, limit;
#if FF_API_INTRA_DC_PRECISION
FF_DISABLE_DEPRECATION_WARNINGS
    legacy_dc = av->intra_dc_precision;
FF_ENABLE_DEPRECATION_WARNINGS
#endif
    if (!vive_mpeg12_admit(av->width, av->height, mpeg2, av->pix_fmt == AV_PIX_FMT_YUV420P,
                           av->strict_std_compliance, c->q_scale_type, av->qmax, av->profile, av->level,
                           c->intra_dc_precision, FF_API_INTRA_DC_PRECISION, legacy_dc,
                           &issue, &maximum, &profile, &level, &precision, &limit))
        return AVERROR(EINVAL);
    av->profile = (int)profile;
    av->level = (int)level;
    if (issue && issue < 7)
        return mpeg12_option_error(av, issue, maximum);
    m->encode_picture_header = mpeg1_encode_picture_header;
    s->encode_mb = mpeg12_encode_mb;
    s->me.mv_penalty = mv_penalty;
    m->fcode_tab = fcode_tab + MAX_MV;
    s->min_qcoeff = -(int)limit;
    s->max_qcoeff = (int)limit;
    if (mpeg2)
        s->mpeg_quant = 1;
    c->intra_dc_precision = (int)precision;
    if (issue)
        return mpeg12_option_error(av, issue, maximum);
    c->y_dc_scale_table = c->c_dc_scale_table = ff_mpeg12_dc_scale_table[precision];
    s->intra_ac_vlc_length = s->intra_ac_vlc_last_length =
        c->intra_vlc_format ? uni_mpeg2_ac_vlc_len : uni_mpeg1_ac_vlc_len;
    s->inter_ac_vlc_length = s->inter_ac_vlc_last_length = uni_mpeg1_ac_vlc_len;

    int ret = ff_mpv_encode_init(av);
    if (ret < 0)
        return ret;
    uint32_t rows[MAX_THREADS][2];
    for (int i = 0; i < c->slice_context_count; i++) {
        rows[i][0] = c->thread_context[i]->start_mb_y;
        rows[i][1] = c->thread_context[i]->end_mb_y;
    }
    uint64_t changed, code, n, d, exact, rate_error, rate_warning, vbv_warning, bad_drop;
    if (!vive_mpeg12_rebalance((uint8_t *)rows, c->slice_context_count * sizeof(*rows), mpeg2, HAVE_BIGENDIAN, &changed))
        return AVERROR(EINVAL);
    if (changed)
        for (int i = 0; i < c->slice_context_count; i++) {
            c->thread_context[i]->start_mb_y = rows[i][0];
            c->thread_context[i]->end_mb_y = rows[i][1];
        }
    if (!vive_mpeg12_encoder_rate((const uint8_t *)ff_mpeg12_frame_rate_tab, 16 * sizeof(*ff_mpeg12_frame_rate_tab),
                                  av->time_base.den, av->time_base.num, mpeg2, av->strict_std_compliance,
                                  HAVE_BIGENDIAN, &code, &n, &d, &exact))
        return AVERROR(EINVAL);
    mpeg->frame_rate_index = code;
    mpeg->frame_rate_ext = (AVRational){ n, d };
    if (!vive_mpeg12_finish_options(exact, av->strict_std_compliance, av->rc_max_rate, av->rc_min_rate,
                                    av->rc_buffer_size, mpeg->drop_frame_timecode, code,
                                    &rate_error, &rate_warning, &vbv_warning, &bad_drop))
        return AVERROR(EINVAL);
    if (rate_error) {
        av_log(av, AV_LOG_ERROR, "MPEG-1/2 does not support %d/%d fps\n", av->time_base.den, av->time_base.num);
        return AVERROR(EINVAL);
    }
    if (rate_warning)
        av_log(av, AV_LOG_INFO, "MPEG-1/2 does not support %d/%d fps, there may be AV sync issues\n",
               av->time_base.den, av->time_base.num);
    if (vbv_warning)
        av_log(av, AV_LOG_INFO, "Warning vbv_delay will be set to 0xFFFF (=VBR) as the specified vbv buffer is too large for the given bitrate!\n");
    if (mpeg->drop_frame_timecode)
        mpeg->tc.flags |= AV_TIMECODE_FLAG_DROPFRAME;
    if (bad_drop) {
        av_log(av, AV_LOG_ERROR, "Drop frame time code only allowed with 1001/30000 fps\n");
        return AVERROR(EINVAL);
    }
    if (mpeg->tc_opt_str) {
        ret = av_timecode_init_from_string(&mpeg->tc, ff_mpeg12_frame_rate_tab[code], mpeg->tc_opt_str, av);
        if (ret < 0)
            return ret;
        mpeg->drop_frame_timecode = !!(mpeg->tc.flags & AV_TIMECODE_FLAG_DROPFRAME);
        mpeg->timecode_frame_start = mpeg->tc.start;
    } else {
        mpeg->timecode_frame_start = 0;
    }
    ff_thread_once(&once, mpeg12_encode_init_static);
    return 0;
}
