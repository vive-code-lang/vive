/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked output setup. */

#include "mux_open_accessors.h"

bool vmo_video_ms_from_ost(uint64_t state)
{
    ViveMuxNewStreamVideo *s = (ViveMuxNewStreamVideo *)(uintptr_t)state;
    s->ms = ms_from_ost(s->ost);
    s->oc = s->mux->fc;
    s->frame_rate = NULL;
    s->max_frame_rate = NULL;
    s->frame_aspect_ratio = NULL;
    s->ret = 0;
    s->st  = s->ost->st;
    opt_match_per_stream_str(s->ost, &s->o->frame_rates, s->oc, s->st, &s->frame_rate);
    return true;
}

VIVE_MUX_READ(vmo_video_has_frame_rate, ViveMuxNewStreamVideo, !!(s->frame_rate))

VIVE_MUX_READ(vmo_video_read_parse_video_rate, ViveMuxNewStreamVideo, (uint64_t)(av_parse_video_rate(&s->ms->frame_rate, s->frame_rate)))

VIVE_MUX_APPLY(vmo_video_log_invalid_framerate_value, ViveMuxNewStreamVideo, (av_log(s->ost, AV_LOG_FATAL, "Invalid framerate value: %s\n", s->frame_rate)))

VIVE_MUX_APPLY(vmo_video_match_max_frame_rates, ViveMuxNewStreamVideo, (opt_match_per_stream_str(s->ost, &s->o->max_frame_rates, s->oc, s->st, &s->max_frame_rate)))

VIVE_MUX_READ(vmo_video_has_max_frame_rate, ViveMuxNewStreamVideo, !!(s->max_frame_rate))

VIVE_MUX_READ(vmo_video_read_parse_video_rate_2, ViveMuxNewStreamVideo, (uint64_t)(av_parse_video_rate(&s->ms->max_frame_rate, s->max_frame_rate)))

VIVE_MUX_APPLY(vmo_video_log_invalid_maximum_framerate_value, ViveMuxNewStreamVideo, (av_log(s->ost, AV_LOG_FATAL, "Invalid maximum framerate value: %s\n", s->max_frame_rate)))

VIVE_MUX_APPLY(vmo_video_log_only_one_of_fpsmax_and_r_can, ViveMuxNewStreamVideo, (av_log(s->ost, AV_LOG_ERROR, "Only one of -fpsmax and -r can be set for a stream.\n")))

VIVE_MUX_APPLY(vmo_video_match_frame_aspect_ratios, ViveMuxNewStreamVideo, (opt_match_per_stream_str(s->ost, &s->o->frame_aspect_ratios, s->oc, s->st, &s->frame_aspect_ratio)))

VIVE_MUX_READ(vmo_video_has_frame_aspect_ratio, ViveMuxNewStreamVideo, !!(s->frame_aspect_ratio))

VIVE_MUX_READ(vmo_video_read_parse_ratio, ViveMuxNewStreamVideo, (uint64_t)(av_parse_ratio(&s->q, s->frame_aspect_ratio, 255, 0, NULL)))

VIVE_MUX_READ(vmo_video_q_num_at_most_0, ViveMuxNewStreamVideo, !!(s->q.num <= 0))

VIVE_MUX_READ(vmo_video_q_den_at_most_0, ViveMuxNewStreamVideo, !!(s->q.den <= 0))

VIVE_MUX_APPLY(vmo_video_log_invalid_aspect_ratio, ViveMuxNewStreamVideo, (av_log(s->ost, AV_LOG_FATAL, "Invalid aspect ratio: %s\n", s->frame_aspect_ratio)))

VIVE_MUX_APPLY(vmo_video_set_ost_frame_aspect_ratio, ViveMuxNewStreamVideo, (s->ost->frame_aspect_ratio = s->q))

VIVE_MUX_READ(vmo_video_has_ost_enc, ViveMuxNewStreamVideo, !!(s->ost->enc))

bool vmo_video_match_frame_sizes(uint64_t state)
{
    ViveMuxNewStreamVideo *s = (ViveMuxNewStreamVideo *)(uintptr_t)state;
    s->video_enc = s->ost->enc->enc_ctx;
    s->p = NULL;
    s->fps_mode = NULL;
    s->frame_size = NULL;
    s->frame_pix_fmt = NULL;
    s->intra_matrix = NULL;
    s->inter_matrix = NULL;
    s->chroma_intra_matrix = NULL;
    s->do_pass = 0;
    opt_match_per_stream_str(s->ost, &s->o->frame_sizes, s->oc, s->st, &s->frame_size);
    return true;
}

VIVE_MUX_READ(vmo_video_has_frame_size, ViveMuxNewStreamVideo, !!(s->frame_size))

VIVE_MUX_APPLY(vmo_video_parse_video_size, ViveMuxNewStreamVideo, (s->ret = av_parse_video_size(&s->video_enc->width, &s->video_enc->height, s->frame_size)))

VIVE_MUX_READ(vmo_video_read_ret, ViveMuxNewStreamVideo, (uint64_t)(s->ret))

VIVE_MUX_APPLY(vmo_video_log_invalid_frame_size, ViveMuxNewStreamVideo, (av_log(s->ost, AV_LOG_FATAL, "Invalid frame size: %s.\n", s->frame_size)))

VIVE_MUX_APPLY(vmo_video_match_frame_pix_fmts, ViveMuxNewStreamVideo, (opt_match_per_stream_str(s->ost, &s->o->frame_pix_fmts, s->oc, s->st, &s->frame_pix_fmt)))

VIVE_MUX_READ(vmo_video_has_frame_pix_fmt, ViveMuxNewStreamVideo, !!(s->frame_pix_fmt))

VIVE_MUX_READ(vmo_video_read_frame_pix_fmt_value, ViveMuxNewStreamVideo, (uint64_t)(*s->frame_pix_fmt))

VIVE_MUX_APPLY(vmo_video_set_keep_pix_fmt_value, ViveMuxNewStreamVideo, (*s->keep_pix_fmt = 1))

VIVE_MUX_READ(vmo_video_has_advance_frame_pix_fmt_value, ViveMuxNewStreamVideo, !!(*++s->frame_pix_fmt))

VIVE_MUX_APPLY(vmo_video_set_frame_pix_fmt, ViveMuxNewStreamVideo, (s->frame_pix_fmt = NULL))

VIVE_MUX_APPLY(vmo_video_pix_fmt_parse, ViveMuxNewStreamVideo, (s->video_enc->pix_fmt = pix_fmt_parse(s->ost, s->frame_pix_fmt)))

VIVE_MUX_READ(vmo_video_read_video_enc_pix_fmt, ViveMuxNewStreamVideo, (uint64_t)(s->video_enc->pix_fmt))

VIVE_MUX_APPLY(vmo_video_match_intra_matrices, ViveMuxNewStreamVideo, (opt_match_per_stream_str(s->ost, &s->o->intra_matrices, s->oc, s->st, &s->intra_matrix)))

VIVE_MUX_READ(vmo_video_has_intra_matrix, ViveMuxNewStreamVideo, !!(s->intra_matrix))

VIVE_MUX_READ(vmo_video_mallocz, ViveMuxNewStreamVideo, !!(s->video_enc->intra_matrix = av_mallocz(sizeof(*s->video_enc->intra_matrix) * 64)))

VIVE_MUX_APPLY(vmo_video_parse_matrix_coeffs, ViveMuxNewStreamVideo, (s->ret = parse_matrix_coeffs(s->ost, s->video_enc->intra_matrix, s->intra_matrix)))

VIVE_MUX_APPLY(vmo_video_match_chroma_intra_matrices, ViveMuxNewStreamVideo, (opt_match_per_stream_str(s->ost, &s->o->chroma_intra_matrices, s->oc, s->st, &s->chroma_intra_matrix)))

VIVE_MUX_READ(vmo_video_has_chroma_intra_matrix, ViveMuxNewStreamVideo, !!(s->chroma_intra_matrix))

VIVE_MUX_READ(vmo_video_mallocz_2, ViveMuxNewStreamVideo, !!(s->video_enc->chroma_intra_matrix = av_mallocz(sizeof(*s->video_enc->chroma_intra_matrix) * 64)))

VIVE_MUX_APPLY(vmo_video_parse_matrix_coeffs_2, ViveMuxNewStreamVideo, (s->ret = parse_matrix_coeffs(s->ost, s->video_enc->chroma_intra_matrix, s->chroma_intra_matrix)))

VIVE_MUX_APPLY(vmo_video_match_inter_matrices, ViveMuxNewStreamVideo, (opt_match_per_stream_str(s->ost, &s->o->inter_matrices, s->oc, s->st, &s->inter_matrix)))

VIVE_MUX_READ(vmo_video_has_inter_matrix, ViveMuxNewStreamVideo, !!(s->inter_matrix))

VIVE_MUX_READ(vmo_video_mallocz_3, ViveMuxNewStreamVideo, !!(s->video_enc->inter_matrix = av_mallocz(sizeof(*s->video_enc->inter_matrix) * 64)))

VIVE_MUX_APPLY(vmo_video_parse_matrix_coeffs_3, ViveMuxNewStreamVideo, (s->ret = parse_matrix_coeffs(s->ost, s->video_enc->inter_matrix, s->inter_matrix)))

VIVE_MUX_APPLY(vmo_video_match_rc_overrides, ViveMuxNewStreamVideo, (opt_match_per_stream_str(s->ost, &s->o->rc_overrides, s->oc, s->st, &s->p)))

VIVE_MUX_APPLY(vmo_video_set_i, ViveMuxNewStreamVideo, (s->i = 0))

VIVE_MUX_READ(vmo_video_has_p, ViveMuxNewStreamVideo, !!(s->p))

VIVE_MUX_APPLY(vmo_video_sscanf, ViveMuxNewStreamVideo, (s->e = sscanf(s->p, "%d,%d,%d", &s->start, &s->end, &s->q_2)))

VIVE_MUX_READ(vmo_video_read_e, ViveMuxNewStreamVideo, (uint64_t)(s->e))

VIVE_MUX_APPLY(vmo_video_log_error_parsing_rc_override, ViveMuxNewStreamVideo, (av_log(s->ost, AV_LOG_FATAL, "error parsing rc_override\n")))

bool vmo_video_realloc_array(uint64_t state)
{
    ViveMuxNewStreamVideo *s = (ViveMuxNewStreamVideo *)(uintptr_t)state;
    s->video_enc->rc_override =
                    av_realloc_array(s->video_enc->rc_override,
                                     s->i + 1, sizeof(RcOverride));
    return true;
}

VIVE_MUX_READ(vmo_video_has_video_enc_rc_override, ViveMuxNewStreamVideo, !!(s->video_enc->rc_override))

VIVE_MUX_APPLY(vmo_video_log_could_not_re_allocate_memory_for_rc_override, ViveMuxNewStreamVideo, (av_log(s->ost, AV_LOG_FATAL, "Could not (re)allocate memory for rc_override.\n")))

bool vmo_video_set_video_enc_rc_override_at_start_frame(uint64_t state)
{
    ViveMuxNewStreamVideo *s = (ViveMuxNewStreamVideo *)(uintptr_t)state;
    s->video_enc->rc_override[s->i].start_frame = s->start;
    s->video_enc->rc_override[s->i].end_frame   = s->end;
    return true;
}

VIVE_MUX_READ(vmo_video_q_above_0, ViveMuxNewStreamVideo, !!(s->q_2 > 0))

bool vmo_video_set_video_enc_rc_override_at_qscale(uint64_t state)
{
    ViveMuxNewStreamVideo *s = (ViveMuxNewStreamVideo *)(uintptr_t)state;
    s->video_enc->rc_override[s->i].qscale         = s->q_2;
    s->video_enc->rc_override[s->i].quality_factor = 1.0;
    return true;
}

bool vmo_video_set_video_enc_rc_override_at_qscale_2(uint64_t state)
{
    ViveMuxNewStreamVideo *s = (ViveMuxNewStreamVideo *)(uintptr_t)state;
    s->video_enc->rc_override[s->i].qscale         = 0;
    s->video_enc->rc_override[s->i].quality_factor = -s->q_2/100.0;
    return true;
}

VIVE_MUX_APPLY(vmo_video_strchr, ViveMuxNewStreamVideo, (s->p = strchr(s->p, '/')))

VIVE_MUX_APPLY(vmo_video_advance_p, ViveMuxNewStreamVideo, (s->p++))

VIVE_MUX_APPLY(vmo_video_advance_i, ViveMuxNewStreamVideo, (s->i++))

bool vmo_video_set_video_enc_rc_override_count(uint64_t state)
{
    ViveMuxNewStreamVideo *s = (ViveMuxNewStreamVideo *)(uintptr_t)state;
    s->video_enc->rc_override_count = s->i;
    opt_match_per_stream_int(s->ost, &s->o->pass, s->oc, s->st, &s->do_pass);
    return true;
}

VIVE_MUX_READ(vmo_video_has_do_pass, ViveMuxNewStreamVideo, !!(s->do_pass))

VIVE_MUX_READ(vmo_video_do_pass_has_1, ViveMuxNewStreamVideo, !!(s->do_pass & 1))

VIVE_MUX_APPLY(vmo_video_set_video_enc_flags, ViveMuxNewStreamVideo, (s->video_enc->flags |= AV_CODEC_FLAG_PASS1))

VIVE_MUX_READ(vmo_video_do_pass_has_2, ViveMuxNewStreamVideo, !!(s->do_pass & 2))

VIVE_MUX_APPLY(vmo_video_set_video_enc_flags_2, ViveMuxNewStreamVideo, (s->video_enc->flags |= AV_CODEC_FLAG_PASS2))

VIVE_MUX_APPLY(vmo_video_match_passlogfiles, ViveMuxNewStreamVideo, (opt_match_per_stream_str(s->ost, &s->o->passlogfiles, s->oc, s->st, &s->ost->logfile_prefix)))

VIVE_MUX_READ(vmo_video_has_ost_logfile_prefix, ViveMuxNewStreamVideo, !!(s->ost->logfile_prefix))

VIVE_MUX_READ(vmo_video_strdup, ViveMuxNewStreamVideo, !!(s->ost->logfile_prefix = av_strdup(s->ost->logfile_prefix)))

VIVE_MUX_APPLY(vmo_video_init_ost_idx, ViveMuxNewStreamVideo, (s->ost_idx = -1))

VIVE_MUX_APPLY(vmo_video_init_idx, ViveMuxNewStreamVideo, (s->idx = 0))

VIVE_MUX_READ(vmo_video_idx_at_most_ost_file_index, ViveMuxNewStreamVideo, !!(s->idx <= s->ost->file->index))

VIVE_MUX_APPLY(vmo_video_set_ost_idx, ViveMuxNewStreamVideo, (s->ost_idx += output_files[s->idx]->nb_streams))

VIVE_MUX_APPLY(vmo_video_advance_idx, ViveMuxNewStreamVideo, (s->idx++))

bool vmo_video_snprintf(uint64_t state)
{
    ViveMuxNewStreamVideo *s = (ViveMuxNewStreamVideo *)(uintptr_t)state;
    snprintf(s->logfilename, sizeof(s->logfilename), "%s-%d.log",
                         s->ost->logfile_prefix ? s->ost->logfile_prefix :
                                               DEFAULT_PASS_LOGFILENAME_PREFIX,
                         s->ost_idx);
    return true;
}

VIVE_MUX_READ(vmo_video_strcmp_libx264, ViveMuxNewStreamVideo, !!(strcmp(s->video_enc->codec->name, "libx264")))

VIVE_MUX_READ(vmo_video_strcmp_libvvenc, ViveMuxNewStreamVideo, !!(strcmp(s->video_enc->codec->name, "libvvenc")))

bool vmo_video_opt_is_set_to_default_by_name_above_0(uint64_t state, uint64_t *value)
{
    ViveMuxNewStreamVideo *s = (ViveMuxNewStreamVideo *)(uintptr_t)state;
    *value = !!(av_opt_is_set_to_default_by_name(s->video_enc, "stats",
                                                         AV_OPT_SEARCH_CHILDREN) > 0);
    return true;
}

bool vmo_video_opt_set_stats(uint64_t state)
{
    ViveMuxNewStreamVideo *s = (ViveMuxNewStreamVideo *)(uintptr_t)state;
    av_opt_set(s->video_enc, "stats", s->logfilename,
                                   AV_OPT_SEARCH_CHILDREN);
    return true;
}

VIVE_MUX_READ(vmo_video_strcmp_libx265, ViveMuxNewStreamVideo, !!(strcmp(s->video_enc->codec->name, "libx265")))

bool vmo_video_opt_is_set_to_default_by_name_above_0_2(uint64_t state, uint64_t *value)
{
    ViveMuxNewStreamVideo *s = (ViveMuxNewStreamVideo *)(uintptr_t)state;
    *value = !!(av_opt_is_set_to_default_by_name(s->video_enc, "x265-stats",
                                                         AV_OPT_SEARCH_CHILDREN) > 0);
    return true;
}

bool vmo_video_opt_set_x265_stats(uint64_t state)
{
    ViveMuxNewStreamVideo *s = (ViveMuxNewStreamVideo *)(uintptr_t)state;
    av_opt_set(s->video_enc, "x265-stats", s->logfilename,
                                   AV_OPT_SEARCH_CHILDREN);
    return true;
}

VIVE_MUX_READ(vmo_video_video_enc_flags_has_av_codec_flag_pass2, ViveMuxNewStreamVideo, !!(s->video_enc->flags & AV_CODEC_FLAG_PASS2))

VIVE_MUX_APPLY(vmo_video_read_file_to_string, ViveMuxNewStreamVideo, (s->logbuffer = read_file_to_string(s->logfilename)))

VIVE_MUX_READ(vmo_video_has_logbuffer, ViveMuxNewStreamVideo, !!(s->logbuffer))

bool vmo_video_log_error_reading_log_file_for_pass_2(uint64_t state)
{
    ViveMuxNewStreamVideo *s = (ViveMuxNewStreamVideo *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_FATAL, "Error reading log file '%s' for pass-2 encoding\n",
                                   s->logfilename);
    return true;
}

VIVE_MUX_APPLY(vmo_video_set_video_enc_stats_in, ViveMuxNewStreamVideo, (s->video_enc->stats_in = s->logbuffer))

VIVE_MUX_READ(vmo_video_video_enc_flags_has_av_codec_flag_pass1, ViveMuxNewStreamVideo, !!(s->video_enc->flags & AV_CODEC_FLAG_PASS1))

VIVE_MUX_APPLY(vmo_video_fopen_utf8, ViveMuxNewStreamVideo, (s->f = fopen_utf8(s->logfilename, "wb")))

VIVE_MUX_READ(vmo_video_has_f, ViveMuxNewStreamVideo, !!(s->f))

bool vmo_video_log_cannot_write_log_file_for_pass_1(uint64_t state)
{
    ViveMuxNewStreamVideo *s = (ViveMuxNewStreamVideo *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_FATAL,
                                   "Cannot write log file '%s' for pass-1 encoding: %s\n",
                                   s->logfilename, strerror(errno));
    return true;
}

bool vmo_video_read_averror(uint64_t state, uint64_t *value)
{
    *value = (uint64_t)(AVERROR(errno));
    return true;
}

VIVE_MUX_APPLY(vmo_video_set_ost_logfile, ViveMuxNewStreamVideo, (s->ost->logfile = s->f))

bool vmo_video_match_force_fps(uint64_t state)
{
    ViveMuxNewStreamVideo *s = (ViveMuxNewStreamVideo *)(uintptr_t)state;
    opt_match_per_stream_int(s->ost, &s->o->force_fps, s->oc, s->st, &s->ms->force_fps);
    s->ost->top_field_first = -1;
    opt_match_per_stream_int(s->ost, &s->o->top_field_first, s->oc, s->st, &s->ost->top_field_first);
    return true;
}

VIVE_MUX_READ(vmo_video_read_ost_top_field_first, ViveMuxNewStreamVideo, (uint64_t)(s->ost->top_field_first))

VIVE_MUX_APPLY(vmo_video_log_top_is_deprecated_use_the_setfield_filter, ViveMuxNewStreamVideo, (av_log(s->ost, AV_LOG_WARNING, "-top is deprecated, use the setfield filter instead\n")))

bool vmo_video_set_vsync_method_value(uint64_t state)
{
    ViveMuxNewStreamVideo *s = (ViveMuxNewStreamVideo *)(uintptr_t)state;
    *s->vsync_method = video_sync_method;
    opt_match_per_stream_str(s->ost, &s->o->fps_mode, s->oc, s->st, &s->fps_mode);
    return true;
}

VIVE_MUX_READ(vmo_video_has_fps_mode, ViveMuxNewStreamVideo, !!(s->fps_mode))

VIVE_MUX_APPLY(vmo_video_parse_and_set_vsync, ViveMuxNewStreamVideo, (s->ret = parse_and_set_vsync(s->fps_mode, s->vsync_method, s->ost->file->index, s->ost->index, 0)))

VIVE_MUX_READ(vmo_video_has_ms_frame_rate_num, ViveMuxNewStreamVideo, !!(s->ms->frame_rate.num))

VIVE_MUX_READ(vmo_video_has_ms_max_frame_rate_num, ViveMuxNewStreamVideo, !!(s->ms->max_frame_rate.num))

VIVE_MUX_READ(vmo_video_read_vsync_method_value, ViveMuxNewStreamVideo, (uint64_t)(*s->vsync_method))

bool vmo_video_log_one_of_r_fpsmax_was_specified(uint64_t state)
{
    ViveMuxNewStreamVideo *s = (ViveMuxNewStreamVideo *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_FATAL, "One of -r/-fpsmax was specified "
                       "together a non-CFR -vsync/-fps_mode. This is contradictory.\n");
    return true;
}

VIVE_MUX_APPLY(vmo_video_set_vsync_method_value_2, ViveMuxNewStreamVideo, (*s->vsync_method = VSYNC_CFR))

VIVE_MUX_READ(vmo_video_strcmp_avi, ViveMuxNewStreamVideo, !!(strcmp(s->oc->oformat->name, "avi")))

VIVE_MUX_APPLY(vmo_video_set_vsync_method_value_3, ViveMuxNewStreamVideo, (*s->vsync_method = VSYNC_VFR))

VIVE_MUX_READ(vmo_video_oc_oformat_flags_has_avfmt_variable_fps, ViveMuxNewStreamVideo, !!(s->oc->oformat->flags & AVFMT_VARIABLE_FPS))

bool vmo_video_set_vsync_method_value_oc_oformat_flags_avfmt_notimestamps_vsyn(uint64_t state)
{
    ViveMuxNewStreamVideo *s = (ViveMuxNewStreamVideo *)(uintptr_t)state;
    *s->vsync_method = ((s->oc->oformat->flags & AVFMT_NOTIMESTAMPS) ?
                                    VSYNC_PASSTHROUGH : VSYNC_VFR);
    return true;
}

VIVE_MUX_READ(vmo_video_has_ost_ist, ViveMuxNewStreamVideo, !!(s->ost->ist))

VIVE_MUX_APPLY(vmo_video_init_ifile, ViveMuxNewStreamVideo, (s->ifile = s->ost->ist->file))

VIVE_MUX_READ(vmo_video_read_ifile_nb_streams, ViveMuxNewStreamVideo, (uint64_t)(s->ifile->nb_streams))

VIVE_MUX_READ(vmo_video_read_ifile_input_ts_offset, ViveMuxNewStreamVideo, (uint64_t)(s->ifile->input_ts_offset))

VIVE_MUX_APPLY(vmo_video_set_vsync_method_value_4, ViveMuxNewStreamVideo, (*s->vsync_method = VSYNC_VSCFR))

bool vmo_video_has_copy_ts(uint64_t state, uint64_t *value)
{
    *value = !!(copy_ts);
    return true;
}

VIVE_MUX_APPLY(vmo_video_set_ms_ts_drop, ViveMuxNewStreamVideo, (s->ms->ts_drop = 1))
