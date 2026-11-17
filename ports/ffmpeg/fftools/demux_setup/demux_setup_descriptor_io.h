/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked input setup. */

#include "demux_setup_accessors.h"

static const AVOption vds_ist_add_opts[] = {
            { "apply_cropping", NULL, 0, AV_OPT_TYPE_INT,
                    { .i64 = CROP_ALL }, CROP_DISABLED, CROP_CONTAINER, AV_OPT_FLAG_DECODING_PARAM, .unit = "apply_cropping" },
                { "none",      NULL, 0, AV_OPT_TYPE_CONST, { .i64 = CROP_DISABLED  }, .unit = "apply_cropping" },
                { "all",       NULL, 0, AV_OPT_TYPE_CONST, { .i64 = CROP_ALL       }, .unit = "apply_cropping" },
                { "codec",     NULL, 0, AV_OPT_TYPE_CONST, { .i64 = CROP_CODEC     }, .unit = "apply_cropping" },
                { "container", NULL, 0, AV_OPT_TYPE_CONST, { .i64 = CROP_CONTAINER }, .unit = "apply_cropping" },
            { NULL },
        };

static const AVClass vds_ist_add_class = {
            .class_name = "apply_cropping",
            .item_name  = av_default_item_name,
            .option     = vds_ist_add_opts,
            .version    = LIBAVUTIL_VERSION_INT,
        };

bool vds_add_demux_stream_alloc(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    s->ic = s->d->f.ctx;
    s->par = s->st->codecpar;
    s->framerate = NULL;
    s->hwaccel_device = NULL;
    s->hwaccel = NULL;
    s->apply_cropping = NULL;
    s->hwaccel_output_format = NULL;
    s->codec_tag = NULL;
    s->bsfs = NULL;
    s->discard_str = NULL;
    s->ds  = demux_stream_alloc(s->d, s->st);
    return true;
}

VIVE_DEMUX_READ(vds_add_has_ds, ViveDemuxIstAdd, !!(s->ds))

bool vds_add_set_ist(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    s->ist = &s->ds->ist;
    s->ds->discard     = 1;
    s->st->discard  = AVDISCARD_ALL;
    s->ds->first_dts   = AV_NOPTS_VALUE;
    s->ds->next_dts    = AV_NOPTS_VALUE;
    s->ds->dec_opts.time_base = s->st->time_base;
    s->ds->ts_scale = 1.0;
    opt_match_per_stream_dbl(s->ist, &s->o->ts_scale, s->ic, s->st, &s->ds->ts_scale);
    s->ds->autorotate = 1;
    opt_match_per_stream_int(s->ist, &s->o->autorotate, s->ic, s->st, &s->ds->autorotate);
    s->ds->apply_cropping = CROP_ALL;
    opt_match_per_stream_str(s->ist, &s->o->apply_cropping, s->ic, s->st, &s->apply_cropping);
    return true;
}

VIVE_DEMUX_READ(vds_add_has_apply_cropping, ViveDemuxIstAdd, !!(s->apply_cropping))

bool vds_add_opt_eval_int(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    s->pclass = &vds_ist_add_class;
    s->ret = av_opt_eval_int(&s->pclass, vds_ist_add_opts, s->apply_cropping, &s->ds->apply_cropping);
    return true;
}

VIVE_DEMUX_READ(vds_add_read_ret, ViveDemuxIstAdd, (uint64_t)(s->ret))

VIVE_DEMUX_APPLY(vds_add_log_invalid_apply_cropping_value, ViveDemuxIstAdd, (av_log(s->ist, AV_LOG_ERROR, "Invalid apply_cropping value '%s'.\n", s->apply_cropping)))

VIVE_DEMUX_APPLY(vds_add_match_codec_tags, ViveDemuxIstAdd, (opt_match_per_stream_str(s->ist, &s->o->codec_tags, s->ic, s->st, &s->codec_tag)))

VIVE_DEMUX_READ(vds_add_has_codec_tag, ViveDemuxIstAdd, !!(s->codec_tag))

VIVE_DEMUX_APPLY(vds_add_strtol, ViveDemuxIstAdd, (s->tag = strtol(s->codec_tag, &s->next, 0)))

VIVE_DEMUX_READ(vds_add_has_next_value, ViveDemuxIstAdd, !!(*s->next))

bool vds_add_memcpy(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    {
        uint8_t initial[4] = { 0 };
        memcpy(s->buf, initial, sizeof(s->buf));
    }
    memcpy(s->buf, s->codec_tag, FFMIN(sizeof(s->buf), strlen(s->codec_tag)));
    s->tag = AV_RL32(s->buf);
    return true;
}

VIVE_DEMUX_APPLY(vds_add_set_st_codecpar_codec_tag, ViveDemuxIstAdd, (s->st->codecpar->codec_tag = s->tag))

VIVE_DEMUX_READ(vds_add_read_st_codecpar_codec_type, ViveDemuxIstAdd, (uint64_t)(s->st->codecpar->codec_type))

VIVE_DEMUX_APPLY(vds_add_add_display_matrix_to_stream, ViveDemuxIstAdd, (s->ret = add_display_matrix_to_stream(s->o, s->ic, s->ist)))

bool vds_add_match_hwaccels(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    opt_match_per_stream_str(s->ist, &s->o->hwaccels, s->ic, s->st, &s->hwaccel);
    opt_match_per_stream_str(s->ist, &s->o->hwaccel_output_formats, s->ic, s->st,
                                           &s->hwaccel_output_format);
    return true;
}

VIVE_DEMUX_READ(vds_add_has_hwaccel_output_format, ViveDemuxIstAdd, !!(s->hwaccel_output_format))

VIVE_DEMUX_READ(vds_add_has_hwaccel, ViveDemuxIstAdd, !!(s->hwaccel))

VIVE_DEMUX_READ(vds_add_strcmp_cuvid, ViveDemuxIstAdd, !!(strcmp(s->hwaccel, "cuvid")))

bool vds_add_log_warning_defaulting_hwaccel_output_format_to_cuda_for_compat(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    av_log(s->ist, AV_LOG_WARNING,
                    "WARNING: defaulting hwaccel_output_format to cuda for compatibility "
                    "with old commandlines. This behaviour is DEPRECATED and will be removed "
                    "in the future. Please explicitly set \"-hwaccel_output_format cuda\".\n");
    s->ds->dec_opts.hwaccel_output_format = AV_PIX_FMT_CUDA;
    return true;
}

VIVE_DEMUX_READ(vds_add_strcmp_qsv, ViveDemuxIstAdd, !!(strcmp(s->hwaccel, "qsv")))

bool vds_add_log_warning_defaulting_hwaccel_output_format_to_qsv_for_compati(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    av_log(s->ist, AV_LOG_WARNING,
                    "WARNING: defaulting hwaccel_output_format to qsv for compatibility "
                    "with old commandlines. This behaviour is DEPRECATED and will be removed "
                    "in the future. Please explicitly set \"-hwaccel_output_format qsv\".\n");
    s->ds->dec_opts.hwaccel_output_format = AV_PIX_FMT_QSV;
    return true;
}

VIVE_DEMUX_READ(vds_add_strcmp_mediacodec, ViveDemuxIstAdd, !!(strcmp(s->hwaccel, "mediacodec")))

VIVE_DEMUX_APPLY(vds_add_set_ds_dec_opts_hwaccel_output_format, ViveDemuxIstAdd, (s->ds->dec_opts.hwaccel_output_format = AV_PIX_FMT_MEDIACODEC))

VIVE_DEMUX_APPLY(vds_add_get_pix_fmt, ViveDemuxIstAdd, (s->ds->dec_opts.hwaccel_output_format = av_get_pix_fmt(s->hwaccel_output_format)))

VIVE_DEMUX_READ(vds_add_read_ds_dec_opts_hwaccel_output_format, ViveDemuxIstAdd, (uint64_t)(s->ds->dec_opts.hwaccel_output_format))

bool vds_add_log_unrecognised_hwaccel_output(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    av_log(s->ist, AV_LOG_FATAL, "Unrecognised hwaccel output "
                           "format: %s", s->hwaccel_output_format);
    return true;
}

VIVE_DEMUX_APPLY(vds_add_set_ds_dec_opts_hwaccel_output_format_2, ViveDemuxIstAdd, (s->ds->dec_opts.hwaccel_output_format = AV_PIX_FMT_NONE))

VIVE_DEMUX_READ(vds_add_strcmp_nvdec, ViveDemuxIstAdd, !!(strcmp(s->hwaccel, "nvdec")))

VIVE_DEMUX_APPLY(vds_add_set_hwaccel, ViveDemuxIstAdd, (s->hwaccel = "cuda"))

VIVE_DEMUX_READ(vds_add_strcmp_none, ViveDemuxIstAdd, !!(strcmp(s->hwaccel, "none")))

VIVE_DEMUX_APPLY(vds_add_set_ds_dec_opts_hwaccel_id, ViveDemuxIstAdd, (s->ds->dec_opts.hwaccel_id = HWACCEL_NONE))

VIVE_DEMUX_READ(vds_add_strcmp_auto, ViveDemuxIstAdd, !!(strcmp(s->hwaccel, "auto")))

VIVE_DEMUX_APPLY(vds_add_set_ds_dec_opts_hwaccel_id_2, ViveDemuxIstAdd, (s->ds->dec_opts.hwaccel_id = HWACCEL_AUTO))

VIVE_DEMUX_APPLY(vds_add_hwdevice_find_type_by_name, ViveDemuxIstAdd, (s->type = av_hwdevice_find_type_by_name(s->hwaccel)))

VIVE_DEMUX_READ(vds_add_read_type, ViveDemuxIstAdd, (uint64_t)(s->type))

bool vds_add_set_ds_dec_opts_hwaccel_id_3(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    s->ds->dec_opts.hwaccel_id = HWACCEL_GENERIC;
    s->ds->dec_opts.hwaccel_device_type = s->type;
    return true;
}

VIVE_DEMUX_READ(vds_add_has_ds_dec_opts_hwaccel_id, ViveDemuxIstAdd, !!(s->ds->dec_opts.hwaccel_id))

bool vds_add_log_unrecognized_hwaccel(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    av_log(s->ist, AV_LOG_FATAL, "Unrecognized hwaccel: %s.\n",
                               s->hwaccel);
    av_log(s->ist, AV_LOG_FATAL, "Supported hwaccels: ");
    s->type = AV_HWDEVICE_TYPE_NONE;
    return true;
}

VIVE_DEMUX_READ(vds_add_read_hwdevice_iterate_types, ViveDemuxIstAdd, (uint64_t)(s->type = av_hwdevice_iterate_types(s->type)))

bool vds_add_log_av_hwdevice_get_type_name_type(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    av_log(s->ist, AV_LOG_FATAL, "%s ",
                                   av_hwdevice_get_type_name(s->type));
    return true;
}

VIVE_DEMUX_APPLY(vds_add_log, ViveDemuxIstAdd, (av_log(s->ist, AV_LOG_FATAL, "\n")))

VIVE_DEMUX_APPLY(vds_add_match_hwaccel_devices, ViveDemuxIstAdd, (opt_match_per_stream_str(s->ist, &s->o->hwaccel_devices, s->ic, s->st, &s->hwaccel_device)))

VIVE_DEMUX_READ(vds_add_has_hwaccel_device, ViveDemuxIstAdd, !!(s->hwaccel_device))

VIVE_DEMUX_APPLY(vds_add_strdup, ViveDemuxIstAdd, (s->ds->dec_opts.hwaccel_device = av_strdup(s->hwaccel_device)))

VIVE_DEMUX_READ(vds_add_has_ds_dec_opts_hwaccel_device, ViveDemuxIstAdd, !!(s->ds->dec_opts.hwaccel_device))

bool vds_add_choose_decoder(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    s->ret = choose_decoder(s->o, s->ist, s->ic, s->st, s->ds->dec_opts.hwaccel_id,
                             s->ds->dec_opts.hwaccel_device_type, &s->ist->dec);
    return true;
}

VIVE_DEMUX_READ(vds_add_has_ist_dec, ViveDemuxIstAdd, !!(s->ist->dec))

bool vds_add_filter_codec_opts(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    s->ret = filter_codec_opts(s->o->g->codec_opts, s->ist->st->codecpar->codec_id,
                                    s->ic, s->st, s->ist->dec, &s->ds->decoder_opts, s->opts_used);
    return true;
}

bool vds_add_set_ds_reinit_filters(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    s->ds->reinit_filters = -1;
    opt_match_per_stream_int(s->ist, &s->o->reinit_filters, s->ic, s->st, &s->ds->reinit_filters);
    s->ds->drop_changed = 0;
    opt_match_per_stream_int(s->ist, &s->o->drop_changed, s->ic, s->st, &s->ds->drop_changed);
    return true;
}

VIVE_DEMUX_READ(vds_add_has_ds_drop_changed, ViveDemuxIstAdd, !!(s->ds->drop_changed))

VIVE_DEMUX_READ(vds_add_has_ds_reinit_filters, ViveDemuxIstAdd, !!(s->ds->reinit_filters))

VIVE_DEMUX_READ(vds_add_ds_reinit_filters_above_0, ViveDemuxIstAdd, !!(s->ds->reinit_filters > 0))

VIVE_DEMUX_APPLY(vds_add_log_drop_changed_and_reinit_filters_both_enabled_these_are, ViveDemuxIstAdd, (av_log(s->ist, AV_LOG_ERROR, "drop_changed and reinit_filters both enabled. These are mutually exclusive.\n")))

VIVE_DEMUX_APPLY(vds_add_set_ds_reinit_filters_2, ViveDemuxIstAdd, (s->ds->reinit_filters = 0))

VIVE_DEMUX_APPLY(vds_add_set_ist_user_set_discard, ViveDemuxIstAdd, (s->ist->user_set_discard = AVDISCARD_NONE))

VIVE_DEMUX_READ(vds_add_has_o_video_disable, ViveDemuxIstAdd, !!(s->o->video_disable))

VIVE_DEMUX_READ(vds_add_read_ist_st_codecpar_codec_type, ViveDemuxIstAdd, (uint64_t)(s->ist->st->codecpar->codec_type))

VIVE_DEMUX_READ(vds_add_has_o_audio_disable, ViveDemuxIstAdd, !!(s->o->audio_disable))

VIVE_DEMUX_READ(vds_add_has_o_subtitle_disable, ViveDemuxIstAdd, !!(s->o->subtitle_disable))

VIVE_DEMUX_READ(vds_add_has_o_data_disable, ViveDemuxIstAdd, !!(s->o->data_disable))

VIVE_DEMUX_APPLY(vds_add_set_ist_user_set_discard_2, ViveDemuxIstAdd, (s->ist->user_set_discard = AVDISCARD_ALL))

VIVE_DEMUX_APPLY(vds_add_match_discard, ViveDemuxIstAdd, (opt_match_per_stream_str(s->ist, &s->o->discard, s->ic, s->st, &s->discard_str)))

VIVE_DEMUX_READ(vds_add_has_discard_str, ViveDemuxIstAdd, !!(s->discard_str))

VIVE_DEMUX_APPLY(vds_add_opt_set_discard, ViveDemuxIstAdd, (s->ret = av_opt_set(s->ist->st, "discard", s->discard_str, 0)))

VIVE_DEMUX_APPLY(vds_add_log_error_parsing_discard, ViveDemuxIstAdd, (av_log(s->ist, AV_LOG_ERROR, "Error parsing discard %s.\n", s->discard_str)))

VIVE_DEMUX_APPLY(vds_add_set_ist_user_set_discard_3, ViveDemuxIstAdd, (s->ist->user_set_discard = s->ist->st->discard))

bool vds_add_set_ds_dec_opts_flags(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    s->ds->dec_opts.flags |= DECODER_FLAG_BITEXACT * !!s->o->bitexact;
    av_dict_set_int(&s->ds->decoder_opts, "apply_cropping",
                        s->ds->apply_cropping && s->ds->apply_cropping != CROP_CONTAINER, 0);
    return true;
}

VIVE_DEMUX_READ(vds_add_has_ds_force_display_matrix, ViveDemuxIstAdd, !!(s->ds->force_display_matrix))

VIVE_DEMUX_READ(vds_add_dict_get, ViveDemuxIstAdd, !!(av_dict_get(s->ds->decoder_opts, "side_data_prefer_packet", NULL, 0)))

bool vds_add_set_buf_at(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    av_strlcpy(s->buf_2, ",", sizeof(s->buf_2));
    return true;
}

VIVE_DEMUX_APPLY(vds_add_set_buf_at_2, ViveDemuxIstAdd, (s->buf_2[0] = '\0'))

bool vds_add_strlcat_displaymatrix(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    av_strlcat(s->buf_2, "displaymatrix", sizeof(s->buf_2));
    av_dict_set(&s->ds->decoder_opts, "side_data_prefer_packet", s->buf_2, AV_DICT_APPEND);
    return true;
}

VIVE_DEMUX_READ(vds_add_ist_st_disposition_has_av_disposition_attached_pic, ViveDemuxIstAdd, !!(s->ist->st->disposition & AV_DISPOSITION_ATTACHED_PIC))

VIVE_DEMUX_APPLY(vds_add_dict_set_thread_type, ViveDemuxIstAdd, (av_dict_set(&s->ds->decoder_opts, "thread_type", "-frame", 0)))

VIVE_DEMUX_READ(vds_add_read_par_codec_type, ViveDemuxIstAdd, (uint64_t)(s->par->codec_type))

VIVE_DEMUX_APPLY(vds_add_match_frame_rates, ViveDemuxIstAdd, (opt_match_per_stream_str(s->ist, &s->o->frame_rates, s->ic, s->st, &s->framerate)))

VIVE_DEMUX_READ(vds_add_has_framerate, ViveDemuxIstAdd, !!(s->framerate))

VIVE_DEMUX_APPLY(vds_add_parse_video_rate, ViveDemuxIstAdd, (s->ret = av_parse_video_rate(&s->ist->framerate, s->framerate)))

bool vds_add_log_error_parsing_framerate(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    av_log(s->ist, AV_LOG_ERROR, "Error parsing framerate %s.\n",
                           s->framerate);
    return true;
}

bool vds_add_set_ist_top_field_first(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    s->ist->top_field_first = -1;
    opt_match_per_stream_int(s->ist, &s->o->top_field_first, s->ic, s->st, &s->ist->top_field_first);
    return true;
}

bool vds_add_match_audio_ch_layouts(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    s->ch_layout_str = NULL;
    opt_match_per_stream_str(s->ist, &s->o->audio_ch_layouts, s->ic, s->st, &s->ch_layout_str);
    return true;
}

VIVE_DEMUX_READ(vds_add_has_ch_layout_str, ViveDemuxIstAdd, !!(s->ch_layout_str))

VIVE_DEMUX_APPLY(vds_add_channel_layout_from_string, ViveDemuxIstAdd, (s->ret = av_channel_layout_from_string(&s->ch_layout, s->ch_layout_str)))

VIVE_DEMUX_APPLY(vds_add_log_error_parsing_channel_layout, ViveDemuxIstAdd, (av_log(s->ist, AV_LOG_ERROR, "Error parsing channel layout %s.\n", s->ch_layout_str)))

VIVE_DEMUX_READ(vds_add_par_ch_layout_nb_channels_at_most_0, ViveDemuxIstAdd, !!(s->par->ch_layout.nb_channels <= 0))

VIVE_DEMUX_READ(vds_add_read_par_ch_layout_nb_channels, ViveDemuxIstAdd, (uint64_t)(s->par->ch_layout.nb_channels))

VIVE_DEMUX_READ(vds_add_read_ch_layout_nb_channels, ViveDemuxIstAdd, (uint64_t)(s->ch_layout.nb_channels))

bool vds_add_channel_layout_uninit(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    av_channel_layout_uninit(&s->par->ch_layout);
    s->par->ch_layout = s->ch_layout;
    return true;
}

bool vds_add_log_specified_channel_layout_has_channels_but_input(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    av_log(s->ist, AV_LOG_ERROR,
                        "Specified channel layout '%s' has %d channels, but input has %d channels.\n",
                        s->ch_layout_str, s->ch_layout.nb_channels, s->par->ch_layout.nb_channels);
    av_channel_layout_uninit(&s->ch_layout);
    return true;
}

bool vds_add_match_guess_layout_max(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    s->guess_layout_max = INT_MAX;
    opt_match_per_stream_int(s->ist, &s->o->guess_layout_max, s->ic, s->st, &s->guess_layout_max);
    guess_input_channel_layout(s->ist, s->par, s->guess_layout_max);
    return true;
}

bool vds_add_match_fix_sub_duration(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    s->canvas_size = NULL;
    opt_match_per_stream_int(s->ist, &s->o->fix_sub_duration, s->ic, s->st, &s->ist->fix_sub_duration);
    opt_match_per_stream_str(s->ist, &s->o->canvas_sizes, s->ic, s->st, &s->canvas_size);
    return true;
}

VIVE_DEMUX_READ(vds_add_has_canvas_size, ViveDemuxIstAdd, !!(s->canvas_size))

bool vds_add_parse_video_size(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    s->ret = av_parse_video_size(&s->par->width, &s->par->height,
                                          s->canvas_size);
    return true;
}

VIVE_DEMUX_APPLY(vds_add_log_invalid_canvas_size, ViveDemuxIstAdd, (av_log(s->ist, AV_LOG_FATAL, "Invalid canvas size: %s.\n", s->canvas_size)))

bool vds_add_assert0(uint64_t state)
{
    av_assert0(0);
    return true;
}

VIVE_DEMUX_APPLY(vds_add_allocate_parameters, ViveDemuxIstAdd, (s->ist->par = avcodec_parameters_alloc()))

VIVE_DEMUX_READ(vds_add_has_ist_par, ViveDemuxIstAdd, !!(s->ist->par))

VIVE_DEMUX_APPLY(vds_add_avcodec_parameters_copy, ViveDemuxIstAdd, (s->ret = avcodec_parameters_copy(s->ist->par, s->par)))

VIVE_DEMUX_APPLY(vds_add_log_error_exporting_stream_parameters, ViveDemuxIstAdd, (av_log(s->ist, AV_LOG_ERROR, "Error exporting stream parameters.\n")))

VIVE_DEMUX_READ(vds_add_has_ist_st_sample_aspect_ratio_num, ViveDemuxIstAdd, !!(s->ist->st->sample_aspect_ratio.num))

VIVE_DEMUX_APPLY(vds_add_set_ist_par_sample_aspect_ratio, ViveDemuxIstAdd, (s->ist->par->sample_aspect_ratio = s->ist->st->sample_aspect_ratio))

VIVE_DEMUX_APPLY(vds_add_match_bitstream_filters, ViveDemuxIstAdd, (opt_match_per_stream_str(s->ist, &s->o->bitstream_filters, s->ic, s->st, &s->bsfs)))

VIVE_DEMUX_READ(vds_add_has_bsfs, ViveDemuxIstAdd, !!(s->bsfs))

VIVE_DEMUX_APPLY(vds_add_parse_bitstream_filters, ViveDemuxIstAdd, (s->ret = av_bsf_list_parse_str(s->bsfs, &s->ds->bsf)))

bool vds_add_log_error_parsing_bitstream_filter_sequence(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    av_log(s->ist, AV_LOG_ERROR,
                       "Error parsing bitstream filter sequence '%s': %s\n",
                       s->bsfs, av_err2str(s->ret));
    return true;
}

VIVE_DEMUX_APPLY(vds_add_avcodec_parameters_copy_2, ViveDemuxIstAdd, (s->ret = avcodec_parameters_copy(s->ds->bsf->par_in, s->ist->par)))

bool vds_add_set_ds_bsf_time_base_in(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    s->ds->bsf->time_base_in = s->ist->st->time_base;
    s->ret = av_bsf_init(s->ds->bsf);
    return true;
}

bool vds_add_log_error_initializing_bitstream_filters(uint64_t state)
{
    ViveDemuxIstAdd *s = (ViveDemuxIstAdd *)(uintptr_t)state;
    av_log(s->ist, AV_LOG_ERROR, "Error initializing bitstream filters: %s\n",
                       av_err2str(s->ret));
    return true;
}

VIVE_DEMUX_APPLY(vds_add_avcodec_parameters_copy_3, ViveDemuxIstAdd, (s->ret = avcodec_parameters_copy(s->ist->par, s->ds->bsf->par_out)))

VIVE_DEMUX_APPLY(vds_add_avcodec_descriptor_get, ViveDemuxIstAdd, (s->ds->codec_desc = avcodec_descriptor_get(s->ist->par->codec_id)))

bool vds_streamalloc_get_media_type_string(uint64_t state)
{
    ViveDemuxDemuxStreamAlloc *s = (ViveDemuxDemuxStreamAlloc *)(uintptr_t)state;
    s->type_str = av_get_media_type_string(s->st->codecpar->codec_type);
    s->f = &s->d->f;
    s->ds = allocate_array_elem(&s->f->streams, sizeof(*s->ds), &s->f->nb_streams);
    return true;
}

VIVE_DEMUX_READ(vds_streamalloc_has_ds, ViveDemuxDemuxStreamAlloc, !!(s->ds))

bool vds_streamalloc_set_ds_sch_idx_stream(uint64_t state)
{
    ViveDemuxDemuxStreamAlloc *s = (ViveDemuxDemuxStreamAlloc *)(uintptr_t)state;
    s->ds->sch_idx_stream = -1;
    s->ds->sch_idx_dec    = -1;
    s->ds->ist.st         = s->st;
    s->ds->ist.file       = s->f;
    s->ds->ist.index      = s->st->index;
    s->ds->ist.class      = &input_stream_class;
    snprintf(s->ds->log_name, sizeof(s->ds->log_name), "%cist#%d:%d/%s",
                 s->type_str ? *s->type_str : '?', s->d->f.index, s->st->index,
                 avcodec_get_name(s->st->codecpar->codec_id));
    return true;
}

VIVE_DEMUX_READ(vds_streamalloc_read_ds, ViveDemuxDemuxStreamAlloc, (uintptr_t)(s->ds))

VIVE_DEMUX_APPLY(vds_filealloc_allocate_array_elem, ViveDemuxDemuxAlloc, (s->d = allocate_array_elem(&input_files, sizeof(*s->d), &nb_input_files)))

VIVE_DEMUX_READ(vds_filealloc_has_d, ViveDemuxDemuxAlloc, !!(s->d))

bool vds_filealloc_set_d_f_class(uint64_t state)
{
    ViveDemuxDemuxAlloc *s = (ViveDemuxDemuxAlloc *)(uintptr_t)state;
    s->d->f.class = &input_file_class;
    s->d->f.index = nb_input_files - 1;
    snprintf(s->d->log_name, sizeof(s->d->log_name), "in#%d", s->d->f.index);
    return true;
}

VIVE_DEMUX_READ(vds_filealloc_read_d, ViveDemuxDemuxAlloc, (uintptr_t)(s->d))
