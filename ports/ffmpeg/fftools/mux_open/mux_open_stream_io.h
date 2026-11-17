/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked output setup. */

#include "mux_open_accessors.h"

bool vmo_ost_allocate_avstream(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    s->oc = s->mux->fc;
    s->src = (SchedulerNode){ .type = SCH_NODE_TYPE_NONE };
    s->encoder_opts = NULL;
    s->ret = 0;
    s->keep_pix_fmt = 0;
    s->autoscale = 1;
    s->threads_manual = 0;
    s->enc_tb = (AVRational){ 0, 0 };
    s->vsync_method = VSYNC_AUTO;
    s->bsfs = NULL;
    s->time_base = NULL;
    s->codec_tag = NULL;
    s->qscale = -1;
    s->st = avformat_new_stream(s->oc, NULL);
    return true;
}

VIVE_MUX_READ(vmo_ost_has_st, ViveMuxOstAdd, !!(s->st))

VIVE_MUX_APPLY(vmo_ost_mux_stream_alloc, ViveMuxOstAdd, (s->ms  = mux_stream_alloc(s->mux, s->type)))

VIVE_MUX_READ(vmo_ost_has_ms, ViveMuxOstAdd, !!(s->ms))

VIVE_MUX_READ(vmo_ost_has_ist, ViveMuxOstAdd, !!(s->ist))

VIVE_MUX_READ(vmo_ost_has_ofilter, ViveMuxOstAdd, !!(s->ofilter))

VIVE_MUX_APPLY(vmo_ost_grow_array, ViveMuxOstAdd, (s->ret = GROW_ARRAY(s->mux->sch_stream_idx, s->mux->nb_sch_stream_idx)))

VIVE_MUX_READ(vmo_ost_read_ret, ViveMuxOstAdd, (uint64_t)(s->ret))

VIVE_MUX_APPLY(vmo_ost_add_scheduler_stream, ViveMuxOstAdd, (s->ret = sch_add_mux_stream(s->mux->sch, s->mux->sch_idx)))

bool vmo_ost_bind_scheduler_stream(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    av_assert0(s->ret == s->mux->nb_sch_stream_idx - 1);
    s->mux->sch_stream_idx[s->ret] = s->ms->ost.index;
    s->ms->sch_idx              = s->ret;
    return true;
}

VIVE_MUX_APPLY(vmo_ost_set_ost, ViveMuxOstAdd, (s->ost = &s->ms->ost))

VIVE_MUX_READ(vmo_ost_has_o_streamid, ViveMuxOstAdd, !!(s->o->streamid))

bool vmo_ost_find_stream_id(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    snprintf(s->idx, sizeof(s->idx), "%d", s->ost->index);
    s->e = av_dict_get(s->o->streamid, s->idx, NULL, 0);
    return true;
}

VIVE_MUX_READ(vmo_ost_has_e, ViveMuxOstAdd, !!(s->e))

VIVE_MUX_APPLY(vmo_ost_strtol, ViveMuxOstAdd, (s->st->id = strtol(s->e->value, &s->p, 0)))

VIVE_MUX_READ(vmo_ost_e_value_at, ViveMuxOstAdd, !!(s->e->value[0]))

VIVE_MUX_READ(vmo_ost_has_p_value, ViveMuxOstAdd, !!(*s->p))

VIVE_MUX_APPLY(vmo_ost_log_invalid_stream_id, ViveMuxOstAdd, (av_log(s->ost, AV_LOG_FATAL, "Invalid stream id: %s\n", s->e->value)))

VIVE_MUX_APPLY(vmo_ost_allocate_parameters, ViveMuxOstAdd, (s->ms->par_in = avcodec_parameters_alloc()))

VIVE_MUX_READ(vmo_ost_has_ms_par_in, ViveMuxOstAdd, !!(s->ms->par_in))

bool vmo_ost_choose_encoder(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    s->ms->last_mux_dts = AV_NOPTS_VALUE;
    s->ost->st         = s->st;
    s->ost->ist        = s->ist;
    s->ost->kf.ref_pts = AV_NOPTS_VALUE;
    s->ms->par_in->codec_type   = s->type;
    s->st->codecpar->codec_type = s->type;
    s->ret = choose_encoder(s->o, s->oc, s->ms, &s->enc);
    return true;
}

VIVE_MUX_APPLY(vmo_ost_log_error_selecting_an_encoder, ViveMuxOstAdd, (av_log(s->ost, AV_LOG_FATAL, "Error selecting an encoder\n")))

VIVE_MUX_READ(vmo_ost_has_enc, ViveMuxOstAdd, !!(s->enc))

bool vmo_ost_sch_add_enc(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    s->ret = sch_add_enc(s->mux->sch, encoder_thread, s->ost,
                              s->ost->type == AVMEDIA_TYPE_SUBTITLE ? NULL : enc_open);
    return true;
}

bool vmo_ost_allocate_encoder(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    s->ms->sch_idx_enc = s->ret;
    s->ret = enc_alloc(&s->ost->enc, s->enc, s->mux->sch, s->ms->sch_idx_enc, s->ost);
    return true;
}

bool vmo_ost_strlcat_value(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    av_strlcat(s->ms->log_name, "/",       sizeof(s->ms->log_name));
    av_strlcat(s->ms->log_name, s->enc->name, sizeof(s->ms->log_name));
    return true;
}

bool vmo_ost_log_streamcopy_requested_for_output_stream_fed(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_ERROR,
                       "Streamcopy requested for output stream fed "
                       "from a complex filtergraph. Filtering and streamcopy "
                       "cannot be used together.\n");
    return true;
}

VIVE_MUX_APPLY(vmo_ost_strlcat_copy, ViveMuxOstAdd, (av_strlcat(s->ms->log_name, "/copy", sizeof(s->ms->log_name))))

bool vmo_ost_log_created_stream_from(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_VERBOSE, "Created %s stream from ",
               av_get_media_type_string(s->type));
    return true;
}

bool vmo_ost_log_input_stream(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_VERBOSE, "input stream %d:%d",
                   s->ist->file->index, s->ist->index);
    return true;
}

bool vmo_ost_log_complex_filtergraph(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_VERBOSE, "complex filtergraph %d:[%s]\n",
                   s->ofilter->graph->index, s->ofilter->name);
    return true;
}

VIVE_MUX_READ(vmo_ost_read_type, ViveMuxOstAdd, (uint64_t)(s->type))

VIVE_MUX_APPLY(vmo_ost_log_attached_file, ViveMuxOstAdd, (av_log(s->ost, AV_LOG_VERBOSE, "attached file")))

bool vmo_ost_assert0(uint64_t state)
{
    av_assert0(0);
    return true;
}

bool vmo_ost_allocate_packet(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_VERBOSE, "\n");
    s->ms->pkt = av_packet_alloc();
    return true;
}

VIVE_MUX_READ(vmo_ost_has_ms_pkt, ViveMuxOstAdd, !!(s->ms->pkt))

VIVE_MUX_READ(vmo_ost_has_ost_enc, ViveMuxOstAdd, !!(s->ost->enc))

bool vmo_ost_filter_codec_opts(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    s->s = NULL;
    s->buf = NULL;
    s->arg = NULL;
    s->enc_stats_pre = NULL;
    s->enc_stats_post = NULL;
    s->mux_stats = NULL;
    s->enc_time_base = NULL;
    s->preset = NULL;
    s->ret = filter_codec_opts(s->o->g->codec_opts, s->enc->id,
                                    s->oc, s->st, s->enc, &s->encoder_opts,
                                    &s->mux->enc_opts_used);
    return true;
}

bool vmo_ost_match_presets(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    opt_match_per_stream_str(s->ost, &s->o->presets, s->oc, s->st, &s->preset);
    opt_match_per_stream_int(s->ost, &s->o->autoscale, s->oc, s->st, &s->autoscale);
    return true;
}

VIVE_MUX_READ(vmo_ost_has_preset, ViveMuxOstAdd, !!(s->preset))

VIVE_MUX_READ(vmo_ost_get_preset_file_2, ViveMuxOstAdd, !!(s->ret = get_preset_file_2(s->preset, s->enc->name, &s->s)))

VIVE_MUX_APPLY(vmo_ost_bprint_init, ViveMuxOstAdd, (av_bprint_init(&s->bprint, 0, AV_BPRINT_SIZE_UNLIMITED)))

bool vmo_ost_read_preset_line(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    av_bprint_clear(&s->bprint);
    s->buf = get_line(s->s, &s->bprint);
    return true;
}

VIVE_MUX_READ(vmo_ost_has_buf, ViveMuxOstAdd, !!(s->buf))

VIVE_MUX_APPLY(vmo_ost_averror, ViveMuxOstAdd, (s->ret = AVERROR(ENOMEM)))

VIVE_MUX_READ(vmo_ost_buf_at, ViveMuxOstAdd, !!(s->buf[0]))

VIVE_MUX_READ(vmo_ost_read_buf_at, ViveMuxOstAdd, (uint64_t)(s->buf[0]))

VIVE_MUX_READ(vmo_ost_has_s_eof_reached, ViveMuxOstAdd, !!(s->s->eof_reached))

VIVE_MUX_READ(vmo_ost_strchr, ViveMuxOstAdd, !!(s->arg = strchr(s->buf, '=')))

bool vmo_ost_log_invalid_line_found_in_the_preset_file(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_FATAL, "Invalid line found in the preset file.\n");
    s->ret = AVERROR(EINVAL);
    return true;
}

bool vmo_ost_set_advance_arg_value(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    *s->arg++ = 0;
    av_dict_set(&s->encoder_opts, s->buf, s->arg, AV_DICT_DONT_OVERWRITE);
    return true;
}

bool vmo_ost_bprint_finalize(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    av_bprint_finalize(&s->bprint, NULL);
    avio_closep(&s->s);
    return true;
}

VIVE_MUX_READ(vmo_ost_has_ret, ViveMuxOstAdd, !!(s->ret))

bool vmo_ost_log_preset_specified_but_could_not_be_opened(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_FATAL,
                       "Preset %s specified, but could not be opened.\n", s->preset);
    return true;
}

VIVE_MUX_APPLY(vmo_ost_match_enc_stats_pre, ViveMuxOstAdd, (opt_match_per_stream_str(s->ost, &s->o->enc_stats_pre, s->oc, s->st, &s->enc_stats_pre)))

VIVE_MUX_READ(vmo_ost_has_enc_stats_pre, ViveMuxOstAdd, !!(s->enc_stats_pre))

bool vmo_ost_initialize_statistics(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    s->format = "{fidx} {sidx} {n} {t}";
    opt_match_per_stream_str(s->ost, &s->o->enc_stats_pre_fmt, s->oc, s->st, &s->format);
    s->ret = enc_stats_init(s->ost, &s->ost->enc_stats_pre, 1, s->enc_stats_pre, s->format);
    return true;
}

VIVE_MUX_APPLY(vmo_ost_match_enc_stats_post, ViveMuxOstAdd, (opt_match_per_stream_str(s->ost, &s->o->enc_stats_post, s->oc, s->st, &s->enc_stats_post)))

VIVE_MUX_READ(vmo_ost_has_enc_stats_post, ViveMuxOstAdd, !!(s->enc_stats_post))

bool vmo_ost_initialize_statistics_2(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    s->format_2 = "{fidx} {sidx} {n} {t}";
    opt_match_per_stream_str(s->ost, &s->o->enc_stats_post_fmt, s->oc, s->st, &s->format_2);
    s->ret = enc_stats_init(s->ost, &s->ost->enc_stats_post, 0, s->enc_stats_post, s->format_2);
    return true;
}

VIVE_MUX_APPLY(vmo_ost_match_mux_stats, ViveMuxOstAdd, (opt_match_per_stream_str(s->ost, &s->o->mux_stats, s->oc, s->st, &s->mux_stats)))

VIVE_MUX_READ(vmo_ost_has_mux_stats, ViveMuxOstAdd, !!(s->mux_stats))

bool vmo_ost_initialize_statistics_3(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    s->format_3 = "{fidx} {sidx} {n} {t}";
    opt_match_per_stream_str(s->ost, &s->o->mux_stats_fmt, s->oc, s->st, &s->format_3);
    s->ret = enc_stats_init(s->ost, &s->ms->stats, 0, s->mux_stats, s->format_3);
    return true;
}

VIVE_MUX_APPLY(vmo_ost_match_enc_time_bases, ViveMuxOstAdd, (opt_match_per_stream_str(s->ost, &s->o->enc_time_bases, s->oc, s->st, &s->enc_time_base)))

VIVE_MUX_READ(vmo_ost_has_enc_time_base, ViveMuxOstAdd, !!(s->enc_time_base))

bool vmo_ost_log_enc_time_base_not_supported_for_subtitles_ignoring(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_WARNING,
                       "-enc_time_base not supported for subtitles, ignoring\n");
    return true;
}

VIVE_MUX_READ(vmo_ost_strcmp_demux, ViveMuxOstAdd, !!(strcmp(s->enc_time_base, "demux")))

VIVE_MUX_APPLY(vmo_ost_set_q, ViveMuxOstAdd, (s->q = (AVRational){ ENC_TIME_BASE_DEMUX, 0 }))

VIVE_MUX_READ(vmo_ost_strcmp_filter, ViveMuxOstAdd, !!(strcmp(s->enc_time_base, "filter")))

VIVE_MUX_APPLY(vmo_ost_set_q_2, ViveMuxOstAdd, (s->q = (AVRational){ ENC_TIME_BASE_FILTER, 0 }))

VIVE_MUX_APPLY(vmo_ost_parse_ratio, ViveMuxOstAdd, (s->ret = av_parse_ratio(&s->q, s->enc_time_base, INT_MAX, 0, NULL)))

VIVE_MUX_READ(vmo_ost_q_den_at_most_0, ViveMuxOstAdd, !!(s->q.den <= 0))

VIVE_MUX_APPLY(vmo_ost_log_invalid_time_base, ViveMuxOstAdd, (av_log(s->ost, AV_LOG_FATAL, "Invalid time base: %s\n", s->enc_time_base)))

VIVE_MUX_APPLY(vmo_ost_set_ret_ret, ViveMuxOstAdd, (s->ret = s->ret))

VIVE_MUX_APPLY(vmo_ost_set_ret_averror, ViveMuxOstAdd, (s->ret = AVERROR(EINVAL)))

VIVE_MUX_READ(vmo_ost_read_q_num, ViveMuxOstAdd, (uint64_t)(s->q.num))

bool vmo_ost_log_enc_time_base_1_is_deprecated(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_WARNING, "-enc_time_base -1 is deprecated,"
                               " use -enc_time_base demux\n");
    return true;
}

VIVE_MUX_APPLY(vmo_ost_set_enc_tb, ViveMuxOstAdd, (s->enc_tb = s->q))

bool vmo_ost_apply_encoder_options(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    s->threads_manual = !!av_dict_get(s->encoder_opts, "threads", NULL, 0);
    s->ret = av_opt_set_dict2(s->ost->enc->enc_ctx, &s->encoder_opts, AV_OPT_SEARCH_CHILDREN);
    return true;
}

bool vmo_ost_log_error_applying_encoder_options(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_ERROR, "Error applying encoder options: %s\n",
                       av_err2str(s->ret));
    return true;
}

VIVE_MUX_APPLY(vmo_ost_check_avoptions, ViveMuxOstAdd, (s->ret = check_avoptions(s->encoder_opts)))

VIVE_MUX_READ(vmo_ost_has_threads_manual, ViveMuxOstAdd, !!(s->threads_manual))

VIVE_MUX_APPLY(vmo_ost_set_ost_enc_enc_ctx_thread_count, ViveMuxOstAdd, (s->ost->enc->enc_ctx->thread_count = 0))

bool vmo_ost_filter_codec_opts_2(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    s->ret = filter_codec_opts(s->o->g->codec_opts, AV_CODEC_ID_NONE, s->oc, s->st,
                                    NULL, &s->encoder_opts,
                                    &s->mux->enc_opts_used);
    return true;
}

VIVE_MUX_READ(vmo_ost_has_o_bitexact, ViveMuxOstAdd, !!(s->o->bitexact))

VIVE_MUX_APPLY(vmo_ost_set_ost_bitexact, ViveMuxOstAdd, (s->ost->bitexact        = 1))

VIVE_MUX_APPLY(vmo_ost_set_ost_bitexact_2, ViveMuxOstAdd, (s->ost->bitexact        = !!(s->ost->enc->enc_ctx->flags & AV_CODEC_FLAG_BITEXACT)))

VIVE_MUX_APPLY(vmo_ost_set_encoder_id, ViveMuxOstAdd, (s->ret = set_encoder_id(s->ost, s->enc)))

VIVE_MUX_APPLY(vmo_ost_match_time_bases, ViveMuxOstAdd, (opt_match_per_stream_str(s->ost, &s->o->time_bases, s->oc, s->st, &s->time_base)))

VIVE_MUX_READ(vmo_ost_has_time_base, ViveMuxOstAdd, !!(s->time_base))

VIVE_MUX_READ(vmo_ost_read_parse_ratio, ViveMuxOstAdd, (uint64_t)(av_parse_ratio(&s->q_2, s->time_base, INT_MAX, 0, NULL)))

VIVE_MUX_READ(vmo_ost_q_num_at_most_0, ViveMuxOstAdd, !!(s->q_2.num <= 0))

VIVE_MUX_READ(vmo_ost_q_den_at_most_0_2, ViveMuxOstAdd, !!(s->q_2.den <= 0))

bool vmo_ost_log_invalid_time_base_2(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_FATAL, "Invalid time base: %s\n", s->time_base);
    s->ret = AVERROR(EINVAL);
    return true;
}

VIVE_MUX_APPLY(vmo_ost_set_st_time_base, ViveMuxOstAdd, (s->st->time_base = s->q_2))

bool vmo_ost_set_ms_max_frames(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    s->ms->max_frames = INT64_MAX;
    opt_match_per_stream_int64(s->ost, &s->o->max_frames, s->oc, s->st, &s->ms->max_frames);
    return true;
}

VIVE_MUX_APPLY(vmo_ost_init_i, ViveMuxOstAdd, (s->i = 0))

VIVE_MUX_READ(vmo_ost_i_below_o_max_frames_nb_opt, ViveMuxOstAdd, !!(s->i < s->o->max_frames.nb_opt))

VIVE_MUX_APPLY(vmo_ost_init_p, ViveMuxOstAdd, (s->p_2 = s->o->max_frames.opt[s->i].specifier))

VIVE_MUX_READ(vmo_ost_has_p_value_2, ViveMuxOstAdd, !!(*s->p_2))

VIVE_MUX_APPLY(vmo_ost_log_applying_unspecific_frames_to_non_video_streams, ViveMuxOstAdd, (av_log(s->ost, AV_LOG_WARNING, "Applying unspecific -frames to non video streams, maybe you meant -vframes ?\n")))

VIVE_MUX_APPLY(vmo_ost_advance_i, ViveMuxOstAdd, (s->i++))

bool vmo_ost_set_ms_copy_prior_start(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    s->ms->copy_prior_start = -1;
    opt_match_per_stream_int(s->ost, &s->o->copy_prior_start, s->oc, s->st, &s->ms->copy_prior_start);
    opt_match_per_stream_str(s->ost, &s->o->bitstream_filters, s->oc, s->st, &s->bsfs);
    return true;
}

VIVE_MUX_READ(vmo_ost_has_bsfs, ViveMuxOstAdd, !!(s->bsfs))

VIVE_MUX_READ(vmo_ost_has_bsfs_value, ViveMuxOstAdd, !!(*s->bsfs))

VIVE_MUX_APPLY(vmo_ost_parse_bitstream_filters, ViveMuxOstAdd, (s->ret = av_bsf_list_parse_str(s->bsfs, &s->ms->bsf_ctx)))

VIVE_MUX_APPLY(vmo_ost_log_error_parsing_bitstream_filter_sequence, ViveMuxOstAdd, (av_log(s->ost, AV_LOG_ERROR, "Error parsing bitstream filter sequence '%s': %s\n", s->bsfs, av_err2str(s->ret))))

VIVE_MUX_APPLY(vmo_ost_match_codec_tags, ViveMuxOstAdd, (opt_match_per_stream_str(s->ost, &s->o->codec_tags, s->oc, s->st, &s->codec_tag)))

VIVE_MUX_READ(vmo_ost_has_codec_tag, ViveMuxOstAdd, !!(s->codec_tag))

VIVE_MUX_APPLY(vmo_ost_strtol_2, ViveMuxOstAdd, (s->tag = strtol(s->codec_tag, &s->next, 0)))

VIVE_MUX_READ(vmo_ost_has_next_value, ViveMuxOstAdd, !!(*s->next))

bool vmo_ost_memcpy(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    {
        uint8_t initial[4] = { 0 };
        memcpy(s->buf_2, initial, sizeof(s->buf_2));
    }
    memcpy(s->buf_2, s->codec_tag, FFMIN(sizeof(s->buf_2), strlen(s->codec_tag)));
    s->tag = AV_RL32(s->buf_2);
    return true;
}

bool vmo_ost_set_ost_st_codecpar_codec_tag(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    s->ost->st->codecpar->codec_tag = s->tag;
    s->ms->par_in->codec_tag = s->tag;
    return true;
}

VIVE_MUX_APPLY(vmo_ost_set_ost_enc_enc_ctx_codec_tag, ViveMuxOstAdd, (s->ost->enc->enc_ctx->codec_tag = s->tag))

VIVE_MUX_APPLY(vmo_ost_match_qscale, ViveMuxOstAdd, (opt_match_per_stream_dbl(s->ost, &s->o->qscale, s->oc, s->st, &s->qscale)))

VIVE_MUX_READ(vmo_ost_qscale_at_least_0, ViveMuxOstAdd, !!(s->qscale >= 0))

bool vmo_ost_apply_quality_scale(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    s->ost->enc->enc_ctx->flags |= AV_CODEC_FLAG_QSCALE;
    s->ost->enc->enc_ctx->global_quality = FF_QP2LAMBDA * s->qscale;
    return true;
}

VIVE_MUX_READ(vmo_ost_read_ms_sch_idx, ViveMuxOstAdd, (uint64_t)(s->ms->sch_idx))

bool vmo_ost_match_max_muxing_queue_size(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    s->max_muxing_queue_size = 128;
    s->muxing_queue_data_threshold = 50 * 1024 * 1024;
    opt_match_per_stream_int(s->ost, &s->o->max_muxing_queue_size, s->oc, s->st,
                                     &s->max_muxing_queue_size);
    opt_match_per_stream_int(s->ost, &s->o->muxing_queue_data_threshold,
                                     s->oc, s->st, &s->muxing_queue_data_threshold);
    sch_mux_stream_buffering(s->mux->sch, s->mux->sch_idx, s->ms->sch_idx,
                                     s->max_muxing_queue_size, s->muxing_queue_data_threshold);
    return true;
}

bool vmo_ost_match_bits_per_raw_sample(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    opt_match_per_stream_int(s->ost, &s->o->bits_per_raw_sample, s->oc, s->st,
                                       &s->ost->bits_per_raw_sample);
    opt_match_per_stream_int(s->ost, &s->o->fix_sub_duration_heartbeat,
                                 s->oc, s->st, &s->ost->fix_sub_duration_heartbeat);
    return true;
}

VIVE_MUX_READ(vmo_ost_oc_oformat_flags_has_avfmt_globalheader, ViveMuxOstAdd, !!(s->oc->oformat->flags & AVFMT_GLOBALHEADER))

VIVE_MUX_APPLY(vmo_ost_set_ost_enc_enc_ctx_flags, ViveMuxOstAdd, (s->ost->enc->enc_ctx->flags |= AV_CODEC_FLAG_GLOBAL_HEADER))

bool vmo_ost_match_copy_initial_nonkeyframes(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    opt_match_per_stream_int(s->ost, &s->o->copy_initial_nonkeyframes,
                                 s->oc, s->st, &s->ms->copy_initial_nonkeyframes);
    return true;
}

VIVE_MUX_APPLY(vmo_ost_new_stream_video, ViveMuxOstAdd, (s->ret = new_stream_video     (s->mux, s->o, s->ost, &s->keep_pix_fmt, &s->vsync_method)))

VIVE_MUX_APPLY(vmo_ost_new_stream_audio, ViveMuxOstAdd, (s->ret = new_stream_audio     (s->mux, s->o, s->ost)))

VIVE_MUX_APPLY(vmo_ost_new_stream_subtitle, ViveMuxOstAdd, (s->ret = new_stream_subtitle  (s->mux, s->o, s->ost)))

bool vmo_ost_ost_bind_filter(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    s->ret = ost_bind_filter(s->mux, s->ms, s->ofilter, s->o, s->enc_tb, s->vsync_method,
                                  s->keep_pix_fmt, s->autoscale, s->threads_manual, s->vs, &s->src);
    return true;
}

VIVE_MUX_READ(vmo_ost_has_ost_ist, ViveMuxOstAdd, !!(s->ost->ist))

VIVE_MUX_APPLY(vmo_ost_ist_use, ViveMuxOstAdd, (s->ret = ist_use(s->ost->ist, !!s->ost->enc, NULL, &s->src)))

bool vmo_ost_log_error_binding_an_input_stream(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_ERROR,
                       "Error binding an input stream\n");
    return true;
}

VIVE_MUX_APPLY(vmo_ost_set_ms_sch_idx_src, ViveMuxOstAdd, (s->ms->sch_idx_src = s->src.idx))

bool vmo_ost_sch_connect(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    s->ret = sch_connect(s->mux->sch,
                                  s->src, SCH_ENC(s->ms->sch_idx_enc));
    return true;
}

VIVE_MUX_APPLY(vmo_ost_sch_enc, ViveMuxOstAdd, (s->src = SCH_ENC(s->ms->sch_idx_enc)))

VIVE_MUX_READ(vmo_ost_read_src_type, ViveMuxOstAdd, (uint64_t)(s->src.type))

bool vmo_ost_sch_connect_2(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    s->ret = sch_connect(s->mux->sch,
                              s->src, SCH_MSTREAM(s->mux->sch_idx, s->ms->sch_idx));
    return true;
}

bool vmo_ost_assert0_2(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    av_assert0(s->type == AVMEDIA_TYPE_ATTACHMENT && s->ms->sch_idx < 0);
    return true;
}

VIVE_MUX_APPLY(vmo_ost_streamcopy_init, ViveMuxOstAdd, (s->ret = streamcopy_init(s->o, s->mux, s->ost, &s->encoder_opts)))

VIVE_MUX_READ(vmo_ost_ost_ist_st_duration_above_0, ViveMuxOstAdd, !!(s->ost->ist->st->duration > 0))

bool vmo_ost_set_ms_stream_duration(uint64_t state)
{
    ViveMuxOstAdd *s = (ViveMuxOstAdd *)(uintptr_t)state;
    s->ms->stream_duration    = s->ist->st->duration;
    s->ms->stream_duration_tb = s->ist->st->time_base;
    return true;
}

VIVE_MUX_READ(vmo_ost_has_post, ViveMuxOstAdd, !!(s->post))

VIVE_MUX_APPLY(vmo_ost_set_post_value, ViveMuxOstAdd, (*s->post = s->ost))

VIVE_MUX_APPLY(vmo_ost_set_ret, ViveMuxOstAdd, (s->ret = 0))

VIVE_MUX_APPLY(vmo_ost_dict_free, ViveMuxOstAdd, (av_dict_free(&s->encoder_opts)))

bool vmo_encid_set_encoder_string_len(uint64_t state)
{
    ViveMuxSetEncoderId *s = (ViveMuxSetEncoderId *)(uintptr_t)state;
    s->cname = s->codec->name;
    s->encoder_string_len = sizeof(LIBAVCODEC_IDENT) + strlen(s->cname) + 2;
    s->encoder_string     = av_mallocz(s->encoder_string_len);
    return true;
}

VIVE_MUX_READ(vmo_encid_has_encoder_string, ViveMuxSetEncoderId, !!(s->encoder_string))

VIVE_MUX_READ(vmo_encid_has_ost_file_bitexact, ViveMuxSetEncoderId, !!(s->ost->file->bitexact))

VIVE_MUX_READ(vmo_encid_has_ost_bitexact, ViveMuxSetEncoderId, !!(s->ost->bitexact))

VIVE_MUX_APPLY(vmo_encid_strlcpy_value, ViveMuxSetEncoderId, (av_strlcpy(s->encoder_string, LIBAVCODEC_IDENT " ", s->encoder_string_len)))

VIVE_MUX_APPLY(vmo_encid_strlcpy_lavc, ViveMuxSetEncoderId, (av_strlcpy(s->encoder_string, "Lavc ", s->encoder_string_len)))

bool vmo_encid_strlcat(uint64_t state)
{
    ViveMuxSetEncoderId *s = (ViveMuxSetEncoderId *)(uintptr_t)state;
    av_strlcat(s->encoder_string, s->cname, s->encoder_string_len);
    av_dict_set(&s->ost->st->metadata, "encoder",  s->encoder_string,
                    AV_DICT_DONT_STRDUP_VAL | AV_DICT_DONT_OVERWRITE);
    return true;
}
