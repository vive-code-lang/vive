/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked output setup. */

#include "mux_open_accessors.h"

bool vmo_filters_match_filter_scripts(uint64_t state)
{
    ViveMuxOstGetFilters *s = (ViveMuxOstGetFilters *)(uintptr_t)state;
    s->filters = NULL;
    s->filters_script = NULL;
    opt_match_per_stream_str(s->ost, &s->o->filter_scripts, s->oc, s->ost->st, &s->filters_script);
    opt_match_per_stream_str(s->ost, &s->o->filters, s->oc, s->ost->st, &s->filters);
    return true;
}

VIVE_MUX_READ(vmo_filters_has_ost_ist, ViveMuxOstGetFilters, !!(s->ost->ist))

VIVE_MUX_READ(vmo_filters_has_filters_script, ViveMuxOstGetFilters, !!(s->filters_script))

VIVE_MUX_READ(vmo_filters_has_filters, ViveMuxOstGetFilters, !!(s->filters))

bool vmo_filters_log_was_specified_for_a_stream_fed_from(uint64_t state)
{
    ViveMuxOstGetFilters *s = (ViveMuxOstGetFilters *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_ERROR,
                       "%s '%s' was specified for a stream fed from a complex "
                       "filtergraph. Simple and complex filtering cannot be used "
                       "together for the same stream.\n",
                       s->filters ? "Filtergraph" : "Filtergraph script",
                       s->filters ? s->filters : s->filters_script

                       );
    return true;
}

VIVE_MUX_APPLY(vmo_filters_log_both_filter_and_filter_script_set, ViveMuxOstGetFilters, (av_log(s->ost, AV_LOG_ERROR, "Both -filter and -filter_script set\n")))

VIVE_MUX_APPLY(vmo_filters_read_file_to_string, ViveMuxOstGetFilters, (*s->dst = read_file_to_string(s->filters_script)))

VIVE_MUX_APPLY(vmo_filters_strdup, ViveMuxOstGetFilters, (*s->dst = av_strdup(s->filters)))

VIVE_MUX_APPLY(vmo_filters_strdup_2, ViveMuxOstGetFilters, (*s->dst = av_strdup(s->ost->type == AVMEDIA_TYPE_VIDEO ? "null" : "anull")))

VIVE_MUX_READ(vmo_filters_has_dst_value, ViveMuxOstGetFilters, !!(*s->dst))

bool vmo_audio_ms_from_ost(uint64_t state)
{
    ViveMuxNewStreamAudio *s = (ViveMuxNewStreamAudio *)(uintptr_t)state;
    s->ms = ms_from_ost(s->ost);
    s->oc = s->mux->fc;
    s->st = s->ost->st;
    return true;
}

VIVE_MUX_READ(vmo_audio_has_ost_enc, ViveMuxNewStreamAudio, !!(s->ost->enc))

bool vmo_audio_match_audio_channels(uint64_t state)
{
    ViveMuxNewStreamAudio *s = (ViveMuxNewStreamAudio *)(uintptr_t)state;
    s->audio_enc = s->ost->enc->enc_ctx;
    s->channels = 0;
    s->layout = NULL;
    s->sample_fmt = NULL;
    opt_match_per_stream_int(s->ost, &s->o->audio_channels, s->oc, s->st, &s->channels);
    return true;
}

VIVE_MUX_READ(vmo_audio_has_channels, ViveMuxNewStreamAudio, !!(s->channels))

bool vmo_audio_set_audio_enc_ch_layout_order(uint64_t state)
{
    ViveMuxNewStreamAudio *s = (ViveMuxNewStreamAudio *)(uintptr_t)state;
    s->audio_enc->ch_layout.order       = AV_CHANNEL_ORDER_UNSPEC;
    s->audio_enc->ch_layout.nb_channels = s->channels;
    return true;
}

VIVE_MUX_APPLY(vmo_audio_match_audio_ch_layouts, ViveMuxNewStreamAudio, (opt_match_per_stream_str(s->ost, &s->o->audio_ch_layouts, s->oc, s->st, &s->layout)))

VIVE_MUX_READ(vmo_audio_has_layout, ViveMuxNewStreamAudio, !!(s->layout))

VIVE_MUX_READ(vmo_audio_read_channel_layout_from_string, ViveMuxNewStreamAudio, (uint64_t)(av_channel_layout_from_string(&s->audio_enc->ch_layout, s->layout)))

VIVE_MUX_APPLY(vmo_audio_log_unknown_channel_layout, ViveMuxNewStreamAudio, (av_log(s->ost, AV_LOG_FATAL, "Unknown channel layout: %s\n", s->layout)))

VIVE_MUX_APPLY(vmo_audio_match_sample_fmts, ViveMuxNewStreamAudio, (opt_match_per_stream_str(s->ost, &s->o->sample_fmts, s->oc, s->st, &s->sample_fmt)))

VIVE_MUX_READ(vmo_audio_has_sample_fmt, ViveMuxNewStreamAudio, !!(s->sample_fmt))

VIVE_MUX_READ(vmo_audio_read_get_sample_fmt, ViveMuxNewStreamAudio, (uint64_t)(s->audio_enc->sample_fmt = av_get_sample_fmt(s->sample_fmt)))

VIVE_MUX_APPLY(vmo_audio_log_invalid_sample_format, ViveMuxNewStreamAudio, (av_log(s->ost, AV_LOG_FATAL, "Invalid sample format '%s'\n", s->sample_fmt)))

bool vmo_audio_match_audio_sample_rate(uint64_t state)
{
    ViveMuxNewStreamAudio *s = (ViveMuxNewStreamAudio *)(uintptr_t)state;
    opt_match_per_stream_int(s->ost, &s->o->audio_sample_rate, s->oc, s->st, &s->audio_enc->sample_rate);
    opt_match_per_stream_str(s->ost, &s->o->apad, s->oc, s->st, &s->ms->apad);
    return true;
}

VIVE_MUX_APPLY(vmo_sub_set_st, ViveMuxNewStreamSubtitle, (s->st  = s->ost->st))

VIVE_MUX_READ(vmo_sub_has_ost_enc, ViveMuxNewStreamSubtitle, !!(s->ost->enc))

bool vmo_sub_avcodec_descriptor_get(uint64_t state)
{
    ViveMuxNewStreamSubtitle *s = (ViveMuxNewStreamSubtitle *)(uintptr_t)state;
    s->subtitle_enc = s->ost->enc->enc_ctx;
    s->input_descriptor = avcodec_descriptor_get(s->ost->ist->par->codec_id);
    s->output_descriptor = avcodec_descriptor_get(s->subtitle_enc->codec_id);
    s->input_props = 0;
    s->output_props = 0;
    s->frame_size = NULL;
    opt_match_per_stream_str(s->ost, &s->o->frame_sizes, s->mux->fc, s->st, &s->frame_size);
    return true;
}

VIVE_MUX_READ(vmo_sub_has_frame_size, ViveMuxNewStreamSubtitle, !!(s->frame_size))

VIVE_MUX_APPLY(vmo_sub_parse_video_size, ViveMuxNewStreamSubtitle, (s->ret = av_parse_video_size(&s->subtitle_enc->width, &s->subtitle_enc->height, s->frame_size)))

VIVE_MUX_READ(vmo_sub_read_ret, ViveMuxNewStreamSubtitle, (uint64_t)(s->ret))

VIVE_MUX_APPLY(vmo_sub_log_invalid_frame_size, ViveMuxNewStreamSubtitle, (av_log(s->ost, AV_LOG_FATAL, "Invalid frame size: %s.\n", s->frame_size)))

VIVE_MUX_READ(vmo_sub_has_input_descriptor, ViveMuxNewStreamSubtitle, !!(s->input_descriptor))

VIVE_MUX_APPLY(vmo_sub_set_input_props, ViveMuxNewStreamSubtitle, (s->input_props = s->input_descriptor->props & (AV_CODEC_PROP_TEXT_SUB | AV_CODEC_PROP_BITMAP_SUB)))

VIVE_MUX_READ(vmo_sub_has_output_descriptor, ViveMuxNewStreamSubtitle, !!(s->output_descriptor))

VIVE_MUX_APPLY(vmo_sub_set_output_props, ViveMuxNewStreamSubtitle, (s->output_props = s->output_descriptor->props & (AV_CODEC_PROP_TEXT_SUB | AV_CODEC_PROP_BITMAP_SUB)))

VIVE_MUX_READ(vmo_sub_has_input_props, ViveMuxNewStreamSubtitle, !!(s->input_props))

VIVE_MUX_READ(vmo_sub_has_output_props, ViveMuxNewStreamSubtitle, !!(s->output_props))

VIVE_MUX_READ(vmo_sub_read_input_props, ViveMuxNewStreamSubtitle, (uint64_t)(s->input_props))

VIVE_MUX_READ(vmo_sub_read_output_props, ViveMuxNewStreamSubtitle, (uint64_t)(s->output_props))

bool vmo_sub_log_subtitle_encoding_currently_only_possible_from_text(uint64_t state)
{
    ViveMuxNewStreamSubtitle *s = (ViveMuxNewStreamSubtitle *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_ERROR,
                       "Subtitle encoding currently only possible from text to text "
                       "or bitmap to bitmap\n");
    return true;
}

bool vmo_bind_snprintf(uint64_t state)
{
    ViveMuxOstBindFilter *s = (ViveMuxOstBindFilter *)(uintptr_t)state;
    s->ost = &s->ms->ost;
    s->enc_ctx = s->ost->enc->enc_ctx;
    s->filters = NULL;
    s->opts = (OutputFilterOptions){
            .enc              = s->enc_ctx->codec,
            .name             = s->name,
            .format           = (s->ost->type == AVMEDIA_TYPE_VIDEO) ?
                                s->enc_ctx->pix_fmt : s->enc_ctx->sample_fmt,
            .width            = s->enc_ctx->width,
            .height           = s->enc_ctx->height,
            .color_space      = s->enc_ctx->colorspace,
            .color_range      = s->enc_ctx->color_range,
            .alpha_mode       = s->enc_ctx->alpha_mode,
            .vsync_method     = s->vsync_method,
            .frame_rate       = s->ms->frame_rate,
            .max_frame_rate   = s->ms->max_frame_rate,
            .sample_rate      = s->enc_ctx->sample_rate,
            .ch_layout        = s->enc_ctx->ch_layout,
            .sws_opts         = s->o->g->sws_dict,
            .swr_opts         = s->o->g->swr_opts,
            .output_tb        = s->enc_tb,
            .trim_start_us    = s->mux->of.start_time,
            .trim_duration_us = s->mux->of.recording_time,
            .ts_offset        = s->mux->of.start_time == AV_NOPTS_VALUE ?
                                0 : s->mux->of.start_time,
            .vs               = s->vs,
            .nb_threads       = -1,

            .flags = OFILTER_FLAG_DISABLE_CONVERT * !!s->keep_pix_fmt |
                     OFILTER_FLAG_AUTOSCALE       * !!s->autoscale    |
                     OFILTER_FLAG_AUDIO_24BIT * !!(av_get_exact_bits_per_sample(s->enc_ctx->codec_id) == 24),
        };
    snprintf(s->name, sizeof(s->name), "#%d:%d", s->mux->of.index, s->ost->index);
    return true;
}

VIVE_MUX_READ(vmo_bind_read_ost_type, ViveMuxOstBindFilter, (uint64_t)(s->ost->type))

VIVE_MUX_READ(vmo_bind_has_keep_pix_fmt, ViveMuxOstBindFilter, !!(s->keep_pix_fmt))

bool vmo_bind_query_supported_formats(uint64_t state)
{
    ViveMuxOstBindFilter *s = (ViveMuxOstBindFilter *)(uintptr_t)state;
    s->ret = avcodec_get_supported_config(s->enc_ctx, NULL,
                                                   AV_CODEC_CONFIG_PIX_FORMAT, 0,
                                                   (const void **) &s->opts.pix_fmts, NULL);
    return true;
}

VIVE_MUX_READ(vmo_bind_read_ret, ViveMuxOstBindFilter, (uint64_t)(s->ret))

VIVE_MUX_READ(vmo_bind_has_ms_force_fps, ViveMuxOstBindFilter, !!(s->ms->force_fps))

bool vmo_bind_query_supported_formats_2(uint64_t state)
{
    ViveMuxOstBindFilter *s = (ViveMuxOstBindFilter *)(uintptr_t)state;
    s->ret = avcodec_get_supported_config(s->enc_ctx, NULL,
                                                   AV_CODEC_CONFIG_FRAME_RATE, 0,
                                                   (const void **) &s->opts.frame_rates, NULL);
    return true;
}

bool vmo_bind_query_supported_formats_3(uint64_t state)
{
    ViveMuxOstBindFilter *s = (ViveMuxOstBindFilter *)(uintptr_t)state;
    s->ret = avcodec_get_supported_config(s->enc_ctx, NULL,
                                               AV_CODEC_CONFIG_COLOR_SPACE, 0,
                                               (const void **) &s->opts.color_spaces, NULL);
    return true;
}

bool vmo_bind_query_supported_formats_4(uint64_t state)
{
    ViveMuxOstBindFilter *s = (ViveMuxOstBindFilter *)(uintptr_t)state;
    s->ret = avcodec_get_supported_config(s->enc_ctx, NULL,
                                               AV_CODEC_CONFIG_COLOR_RANGE, 0,
                                               (const void **) &s->opts.color_ranges, NULL);
    return true;
}

bool vmo_bind_query_supported_formats_5(uint64_t state)
{
    ViveMuxOstBindFilter *s = (ViveMuxOstBindFilter *)(uintptr_t)state;
    s->ret = avcodec_get_supported_config(s->enc_ctx, NULL,
                                               AV_CODEC_CONFIG_ALPHA_MODE, 0,
                                               (const void **) &s->opts.alpha_modes, NULL);
    return true;
}

bool vmo_bind_query_supported_formats_6(uint64_t state)
{
    ViveMuxOstBindFilter *s = (ViveMuxOstBindFilter *)(uintptr_t)state;
    s->ret = avcodec_get_supported_config(s->enc_ctx, NULL,
                                               AV_CODEC_CONFIG_SAMPLE_FORMAT, 0,
                                               (const void **) &s->opts.sample_fmts, NULL);
    return true;
}

bool vmo_bind_query_supported_formats_7(uint64_t state)
{
    ViveMuxOstBindFilter *s = (ViveMuxOstBindFilter *)(uintptr_t)state;
    s->ret = avcodec_get_supported_config(s->enc_ctx, NULL,
                                               AV_CODEC_CONFIG_SAMPLE_RATE, 0,
                                               (const void **) &s->opts.sample_rates, NULL);
    return true;
}

bool vmo_bind_query_supported_formats_8(uint64_t state)
{
    ViveMuxOstBindFilter *s = (ViveMuxOstBindFilter *)(uintptr_t)state;
    s->ret = avcodec_get_supported_config(s->enc_ctx, NULL,
                                               AV_CODEC_CONFIG_CHANNEL_LAYOUT, 0,
                                               (const void **) &s->opts.ch_layouts, NULL);
    return true;
}

VIVE_MUX_READ(vmo_bind_has_threads_manual, ViveMuxOstBindFilter, !!(s->threads_manual))

VIVE_MUX_APPLY(vmo_bind_opt_get_int_threads, ViveMuxOstBindFilter, (s->ret = av_opt_get_int(s->enc_ctx, "threads", 0, &s->opts.nb_threads)))

VIVE_MUX_APPLY(vmo_bind_ost_get_filters, ViveMuxOstBindFilter, (s->ret = ost_get_filters(s->o, s->mux->fc, s->ost, &s->filters)))

VIVE_MUX_READ(vmo_bind_has_ofilter, ViveMuxOstBindFilter, !!(s->ofilter))

bool vmo_bind_assert0(uint64_t state)
{
    ViveMuxOstBindFilter *s = (ViveMuxOstBindFilter *)(uintptr_t)state;
    av_assert0(!s->filters);
    s->ost->filter = s->ofilter;
    s->ret = ofilter_bind_enc(s->ofilter, s->ms->sch_idx_enc, &s->opts);
    return true;
}

bool vmo_bind_fg_create_simple(uint64_t state)
{
    ViveMuxOstBindFilter *s = (ViveMuxOstBindFilter *)(uintptr_t)state;
    s->ret = fg_create_simple(&s->ost->fg_simple, s->ost->ist, &s->filters,
                                   s->mux->sch, s->ms->sch_idx_enc, &s->opts);
    return true;
}

VIVE_MUX_APPLY(vmo_bind_set_ost_filter, ViveMuxOstBindFilter, (s->ost->filter = s->ost->fg_simple->outputs[0]))

VIVE_MUX_APPLY(vmo_bind_sch_enc, ViveMuxOstBindFilter, (*s->src = SCH_ENC(s->ms->sch_idx_enc)))

bool vmo_copy_ms_from_ost(uint64_t state)
{
    ViveMuxStreamcopyInit *s = (ViveMuxStreamcopyInit *)(uintptr_t)state;
    s->ms = ms_from_ost(s->ost);
    s->ist = s->ost->ist;
    s->ifile = s->ist->file;
    s->par = s->ms->par_in;
    s->codec_tag = s->par->codec_tag;
    s->codec_ctx = NULL;
    s->fr = s->ms->frame_rate;
    s->ret = 0;
    s->filters = NULL;
    s->filters_script = NULL;
    opt_match_per_stream_str(s->ost, &s->o->filter_scripts, s->mux->fc, s->ost->st, &s->filters_script);
    opt_match_per_stream_str(s->ost, &s->o->filters, s->mux->fc, s->ost->st, &s->filters);
    return true;
}

VIVE_MUX_READ(vmo_copy_has_filters_script, ViveMuxStreamcopyInit, !!(s->filters_script))

VIVE_MUX_READ(vmo_copy_has_filters, ViveMuxStreamcopyInit, !!(s->filters))

bool vmo_copy_log_was_specified_but_codec_copy_was_selected(uint64_t state)
{
    ViveMuxStreamcopyInit *s = (ViveMuxStreamcopyInit *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_ERROR,
                   "%s '%s' was specified, but codec copy was selected. "
                   "Filtering and streamcopy cannot be used together.\n",
                   s->filters ? "Filtergraph" : "Filtergraph script",
                   s->filters ? s->filters : s->filters_script

                   );
    return true;
}

VIVE_MUX_APPLY(vmo_copy_avcodec_alloc_context3, ViveMuxStreamcopyInit, (s->codec_ctx = avcodec_alloc_context3(NULL)))

VIVE_MUX_READ(vmo_copy_has_codec_ctx, ViveMuxStreamcopyInit, !!(s->codec_ctx))

VIVE_MUX_APPLY(vmo_copy_avcodec_parameters_to_context, ViveMuxStreamcopyInit, (s->ret = avcodec_parameters_to_context(s->codec_ctx, s->ist->par)))

VIVE_MUX_READ(vmo_copy_read_ret, ViveMuxStreamcopyInit, (uint64_t)(s->ret))

VIVE_MUX_APPLY(vmo_copy_opt_set_dict, ViveMuxStreamcopyInit, (s->ret = av_opt_set_dict(s->codec_ctx, s->encoder_opts)))

bool vmo_copy_log_error_setting_up_codec_context_options(uint64_t state)
{
    ViveMuxStreamcopyInit *s = (ViveMuxStreamcopyInit *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_FATAL,
                   "Error setting up codec context options.\n");
    return true;
}

VIVE_MUX_APPLY(vmo_copy_avcodec_parameters_from_context, ViveMuxStreamcopyInit, (s->ret = avcodec_parameters_from_context(s->par, s->codec_ctx)))

bool vmo_copy_log_error_getting_reference_codec_parameters(uint64_t state)
{
    ViveMuxStreamcopyInit *s = (ViveMuxStreamcopyInit *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_FATAL,
                   "Error getting reference codec parameters.\n");
    return true;
}

VIVE_MUX_READ(vmo_copy_has_codec_tag, ViveMuxStreamcopyInit, !!(s->codec_tag))

VIVE_MUX_APPLY(vmo_copy_init_ct, ViveMuxStreamcopyInit, (s->ct = s->mux->fc->oformat->codec_tag))

VIVE_MUX_READ(vmo_copy_has_ct, ViveMuxStreamcopyInit, !!(s->ct))

VIVE_MUX_READ(vmo_copy_read_codec_get_id, ViveMuxStreamcopyInit, (uint64_t)(av_codec_get_id (s->ct, s->par->codec_tag)))

VIVE_MUX_READ(vmo_copy_read_par_codec_id, ViveMuxStreamcopyInit, (uint64_t)(s->par->codec_id))

VIVE_MUX_READ(vmo_copy_codec_get_tag2, ViveMuxStreamcopyInit, !!(av_codec_get_tag2(s->ct, s->par->codec_id, &s->codec_tag_tmp)))

VIVE_MUX_APPLY(vmo_copy_set_codec_tag, ViveMuxStreamcopyInit, (s->codec_tag = s->par->codec_tag))

VIVE_MUX_APPLY(vmo_copy_set_par_codec_tag, ViveMuxStreamcopyInit, (s->par->codec_tag = s->codec_tag))

VIVE_MUX_READ(vmo_copy_has_fr_num, ViveMuxStreamcopyInit, !!(s->fr.num))

VIVE_MUX_APPLY(vmo_copy_set_fr, ViveMuxStreamcopyInit, (s->fr = s->ist->framerate))

VIVE_MUX_APPLY(vmo_copy_set_ost_st_avg_frame_rate, ViveMuxStreamcopyInit, (s->ost->st->avg_frame_rate = s->fr))

VIVE_MUX_APPLY(vmo_copy_set_ost_st_avg_frame_rate_2, ViveMuxStreamcopyInit, (s->ost->st->avg_frame_rate = s->ist->st->avg_frame_rate))

VIVE_MUX_READ(vmo_copy_ost_st_time_base_num_at_most_0, ViveMuxStreamcopyInit, !!(s->ost->st->time_base.num <= 0))

VIVE_MUX_READ(vmo_copy_ost_st_time_base_den_at_most_0, ViveMuxStreamcopyInit, !!(s->ost->st->time_base.den <= 0))

VIVE_MUX_APPLY(vmo_copy_inv_q, ViveMuxStreamcopyInit, (s->ost->st->time_base = av_inv_q(s->fr)))

VIVE_MUX_APPLY(vmo_copy_add_q, ViveMuxStreamcopyInit, (s->ost->st->time_base = av_add_q(s->ist->st->time_base, (AVRational){0, 1})))

VIVE_MUX_READ(vmo_copy_has_ms_copy_prior_start, ViveMuxStreamcopyInit, !!(s->ms->copy_prior_start))

VIVE_MUX_READ(vmo_copy_read_mux_of_start_time, ViveMuxStreamcopyInit, (uint64_t)(s->mux->of.start_time))

VIVE_MUX_APPLY(vmo_copy_set_ms_ts_copy_start_0, ViveMuxStreamcopyInit, (s->ms->ts_copy_start = 0))

VIVE_MUX_APPLY(vmo_copy_set_ms_ts_copy_start_mux_of_start_time, ViveMuxStreamcopyInit, (s->ms->ts_copy_start = s->mux->of.start_time))

bool vmo_copy_has_copy_ts(uint64_t state, uint64_t *value)
{
    *value = !!(copy_ts);
    return true;
}

VIVE_MUX_READ(vmo_copy_read_ifile_start_time, ViveMuxStreamcopyInit, (uint64_t)(s->ifile->start_time))

bool vmo_copy_ffmax(uint64_t state)
{
    ViveMuxStreamcopyInit *s = (ViveMuxStreamcopyInit *)(uintptr_t)state;
    s->ms->ts_copy_start = FFMAX(s->ms->ts_copy_start,
                                          s->ifile->start_time + s->ifile->ts_offset);
    return true;
}

VIVE_MUX_APPLY(vmo_copy_init_i, ViveMuxStreamcopyInit, (s->i = 0))

VIVE_MUX_READ(vmo_copy_i_below_ist_st_codecpar_nb_coded_side_data, ViveMuxStreamcopyInit, !!(s->i < s->ist->st->codecpar->nb_coded_side_data))

bool vmo_copy_packet_side_data_new(uint64_t state)
{
    ViveMuxStreamcopyInit *s = (ViveMuxStreamcopyInit *)(uintptr_t)state;
    s->sd_src = &s->ist->st->codecpar->coded_side_data[s->i];
    s->sd_dst = av_packet_side_data_new(&s->ost->st->codecpar->coded_side_data,
                                             &s->ost->st->codecpar->nb_coded_side_data,
                                             s->sd_src->type, s->sd_src->size, 0);
    return true;
}

VIVE_MUX_READ(vmo_copy_has_sd_dst, ViveMuxStreamcopyInit, !!(s->sd_dst))

VIVE_MUX_APPLY(vmo_copy_averror, ViveMuxStreamcopyInit, (s->ret = AVERROR(ENOMEM)))

VIVE_MUX_APPLY(vmo_copy_memcpy, ViveMuxStreamcopyInit, (memcpy(s->sd_dst->data, s->sd_src->data, s->sd_src->size)))

VIVE_MUX_APPLY(vmo_copy_advance_i, ViveMuxStreamcopyInit, (s->i++))

VIVE_MUX_READ(vmo_copy_read_par_codec_type, ViveMuxStreamcopyInit, (uint64_t)(s->par->codec_type))

VIVE_MUX_READ(vmo_copy_read_par_block_align, ViveMuxStreamcopyInit, (uint64_t)(s->par->block_align))

VIVE_MUX_APPLY(vmo_copy_set_par_block_align, ViveMuxStreamcopyInit, (s->par->block_align = 0))

VIVE_MUX_READ(vmo_copy_has_ost_frame_aspect_ratio_num, ViveMuxStreamcopyInit, !!(s->ost->frame_aspect_ratio.num))

bool vmo_copy_mul_q(uint64_t state)
{
    ViveMuxStreamcopyInit *s = (ViveMuxStreamcopyInit *)(uintptr_t)state;
    s->sar =
                    av_mul_q(s->ost->frame_aspect_ratio,
                             (AVRational){ s->par->height, s->par->width });
    av_log(s->ost, AV_LOG_WARNING, "Overriding aspect ratio "
                       "with stream copy may produce invalid files\n");
    return true;
}

VIVE_MUX_READ(vmo_copy_has_ist_st_sample_aspect_ratio_num, ViveMuxStreamcopyInit, !!(s->ist->st->sample_aspect_ratio.num))

VIVE_MUX_APPLY(vmo_copy_set_sar, ViveMuxStreamcopyInit, (s->sar = s->ist->st->sample_aspect_ratio))

VIVE_MUX_APPLY(vmo_copy_set_sar_2, ViveMuxStreamcopyInit, (s->sar = s->par->sample_aspect_ratio))

bool vmo_copy_set_ost_st_sample_aspect_ratio(uint64_t state)
{
    ViveMuxStreamcopyInit *s = (ViveMuxStreamcopyInit *)(uintptr_t)state;
    s->ost->st->sample_aspect_ratio = s->par->sample_aspect_ratio = s->sar;
    s->ost->st->r_frame_rate = s->ist->st->r_frame_rate;
    return true;
}

VIVE_MUX_APPLY(vmo_copy_avcodec_free_context, ViveMuxStreamcopyInit, (avcodec_free_context(&s->codec_ctx)))
