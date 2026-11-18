/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* AV field access, rational arithmetic and ownership operations for finish.vive. */
#include "finish_abi.h"

static AVFormatContext *df_context(uint64_t context) { return (AVFormatContext *)(uintptr_t)context; }
static AVStream *df_stream(uint64_t stream) { return (AVStream *)(uintptr_t)stream; }
static FFStream *df_internal(uint64_t stream) { return ffstream(df_stream(stream)); }
static AVCodecContext *df_codec(uint64_t stream) { return df_internal(stream)->avctx; }
static AVCPBProperties *df_props(uint64_t props) { return (AVCPBProperties *)(uintptr_t)props; }
static AVStreamGroup *df_group(uint64_t group) { return (AVStreamGroup *)(uintptr_t)group; }

bool ff_vive_df_codec(uint64_t stream, uint64_t *kind, uint64_t *raw, uint64_t *tag, uint64_t *bits, uint64_t *service)
{
    AVCodecContext *c = df_codec(stream);
    *kind = c->codec_type;
    *raw = c->codec_id == AV_CODEC_ID_RAWVIDEO;
    *tag = c->codec_tag;
    *bits = c->bits_per_coded_sample;
    *service = c->audio_service_type;
    return true;
}

bool ff_vive_df_raw_tag(uint64_t stream, uint64_t *tag, uint64_t *matches)
{
    AVCodecContext *c = df_codec(stream);
    *tag = avcodec_pix_fmt_to_codec_tag(c->pix_fmt);
    *matches = avpriv_pix_fmt_find(PIX_FMT_LIST_RAW, *tag) == c->pix_fmt;
    return true;
}

bool ff_vive_df_set_tag(uint64_t stream, uint64_t tag)
{
    df_codec(stream)->codec_tag = tag;
    return true;
}

bool ff_vive_df_duration(uint64_t stream, uint64_t *fields, uint64_t *duration, uint64_t *avg, uint64_t *num, uint64_t *den)
{
    AVStream *s = df_stream(stream);
    *fields = ffstream(s)->info->codec_info_duration_fields;
    *duration = ffstream(s)->info->codec_info_duration;
    *avg = s->avg_frame_rate.num;
    *num = s->time_base.num;
    *den = s->time_base.den;
    return true;
}

bool ff_vive_df_set_average(uint64_t stream, uint64_t num, uint64_t den)
{
    df_stream(stream)->avg_frame_rate = (AVRational){ (int)num, (int)den };
    return true;
}

bool ff_vive_df_standard_fps(uint64_t index, uint64_t *fps)
{
    *fps = get_std_framerate(index);
    return true;
}

bool ff_vive_df_standard_rates(uint64_t context, uint64_t stream, uint64_t *prefer, uint64_t *cn, uint64_t *cd)
{
    AVRational fr = df_codec(stream)->framerate;
    *prefer = !!(ffifmt(df_context(context)->iformat)->flags_internal & FF_INFMT_FLAG_PREFER_CODEC_FRAMERATE);
    *cn = fr.num;
    *cd = fr.den;
    return true;
}

bool ff_vive_df_video(uint64_t stream, uint64_t *rate, uint64_t *fields, uint64_t *cn, uint64_t *cd, uint64_t *dar_num, uint64_t *dar_den, uint64_t *height, uint64_t *width)
{
    AVStream *s = df_stream(stream);
    FFStream *sti = ffstream(s);
    *rate = s->r_frame_rate.num;
    *fields = sti->codec_desc && (sti->codec_desc->props & AV_CODEC_PROP_FIELDS);
    *cn = sti->avctx->framerate.num;
    *cd = sti->avctx->framerate.den;
    *dar_num = sti->display_aspect_ratio.num;
    *dar_den = sti->display_aspect_ratio.den;
    *height = sti->avctx->height;
    *width = sti->avctx->width;
    return true;
}

bool ff_vive_df_set_aspect(uint64_t stream, uint64_t num, uint64_t den)
{
    df_stream(stream)->sample_aspect_ratio = (AVRational){ (int)num, (int)den };
    return true;
}

bool ff_vive_df_set_rate(uint64_t stream, uint64_t num, uint64_t den)
{
    df_stream(stream)->r_frame_rate = (AVRational){ (int)num, (int)den };
    return true;
}

bool ff_vive_df_codec_rate(uint64_t stream)
{
    df_stream(stream)->codecpar->framerate = df_codec(stream)->framerate;
    return true;
}

bool ff_vive_df_audio_bits(uint64_t stream)
{
    AVCodecContext *c = df_codec(stream);
    c->bits_per_coded_sample = av_get_bits_per_sample(c->codec_id);
    return true;
}

bool ff_vive_df_disposition(uint64_t stream, uint64_t value)
{
    df_stream(stream)->disposition = value;
    return true;
}

bool ff_vive_df_timings(uint64_t context, uint64_t offset)
{
    estimate_timings(df_context(context), (int64_t)offset);
    return true;
}

bool ff_vive_df_clear_skip(uint64_t context)
{
    av_opt_set_int(df_context(context), "skip_clear", 0, AV_OPT_SEARCH_CHILDREN);
    return true;
}

bool ff_vive_df_parameters_state(uint64_t stream, uint64_t *initialized, uint64_t *kind, uint64_t *fmt)
{
    AVStream *s = df_stream(stream);
    *initialized = ffstream(s)->avctx_inited;
    *kind = s->codecpar->codec_type;
    *fmt = s->codecpar->format;
    return true;
}

bool ff_vive_df_sample_format(uint64_t stream)
{
    df_stream(stream)->codecpar->format = df_codec(stream)->sample_fmt;
    return true;
}

bool ff_vive_df_check_parameters(uint64_t stream, uint64_t *complete, uint64_t *message)
{
    const char *why = NULL;
    *complete = has_codec_parameters(df_stream(stream), &why);
    *message = (uintptr_t)why;
    return true;
}

bool ff_vive_df_warning(uint64_t context, uint64_t index, uint64_t stream, uint64_t message)
{
    AVFormatContext *ic = df_context(context);
    char buf[256];
    avcodec_string(buf, sizeof(buf), df_codec(stream), 0);
    av_log(ic, AV_LOG_WARNING,
           "Could not find codec parameters for stream %d (%s): %s\n"
           "Consider increasing the value for the 'analyzeduration' (%"PRId64") and 'probesize' (%"PRId64") options\n",
           (int)index, buf, (const char *)(uintptr_t)message, ic->max_analyze_duration, ic->probesize);
    return true;
}

bool ff_vive_df_chapters(uint64_t context, uint64_t *status)
{
    *status = compute_chapters_end(df_context(context));
    return true;
}

bool ff_vive_df_from_context(uint64_t context, uint64_t stream, uint64_t *status)
{
    *status = parameters_from_context(df_context(context), df_stream(stream)->codecpar, df_codec(stream));
    return true;
}

bool ff_vive_df_rc_fields(uint64_t stream, uint64_t *size, uint64_t *minrate, uint64_t *maxrate)
{
    AVCodecContext *c = df_codec(stream);
    *size = c->rc_buffer_size;
    *minrate = c->rc_min_rate;
    *maxrate = c->rc_max_rate;
    return true;
}

bool ff_vive_df_cpb_new(uint64_t *props, uint64_t *size)
{
    size_t bytes = 0;
    *props = (uintptr_t)av_cpb_properties_alloc(&bytes);
    *size = bytes;
    return true;
}

bool ff_vive_df_cpb_buffer(uint64_t props, uint64_t size)
{
    df_props(props)->buffer_size = size;
    return true;
}

bool ff_vive_df_cpb_min(uint64_t props, uint64_t value)
{
    df_props(props)->min_bitrate = value;
    return true;
}

bool ff_vive_df_cpb_max(uint64_t props, uint64_t value)
{
    df_props(props)->max_bitrate = value;
    return true;
}

bool ff_vive_df_cpb_add(uint64_t stream, uint64_t props, uint64_t size, uint64_t *added)
{
    AVCodecParameters *p = df_stream(stream)->codecpar;
    *added = !!av_packet_side_data_add(&p->coded_side_data, &p->nb_coded_side_data,
                                      AV_PKT_DATA_CPB_PROPERTIES, (uint8_t *)(uintptr_t)props, size, 0);
    return true;
}

bool ff_vive_df_cpb_free(uint64_t props)
{
    av_free(df_props(props));
    return true;
}

bool ff_vive_df_uninit(uint64_t stream)
{
    df_internal(stream)->avctx_inited = 0;
    return true;
}

bool ff_vive_df_group_count(uint64_t context, uint64_t *count)
{
    *count = df_context(context)->nb_stream_groups;
    return true;
}

bool ff_vive_df_lcevc(uint64_t context, uint64_t index, uint64_t *group)
{
    AVStreamGroup *g = df_context(context)->stream_groups[index];
    *group = g->type == AV_STREAM_GROUP_PARAMS_LCEVC ? (uintptr_t)g : 0;
    return true;
}

bool ff_vive_df_dimensions(uint64_t group, uint64_t *width, uint64_t *height)
{
    AVStreamGroupLCEVC *p = df_group(group)->params.lcevc;
    *width = p->width;
    *height = p->height;
    return true;
}

bool ff_vive_df_set_dimensions(uint64_t group)
{
    AVStreamGroup *g = df_group(group);
    AVStreamGroupLCEVC *p = g->params.lcevc;
    const AVCodecParameters *c = g->streams[p->lcevc_index]->codecpar;
    p->width = c->width;
    p->height = c->height;
    return true;
}

bool ff_vive_df_info(uint64_t stream, uint64_t *info)
{
    *info = (uintptr_t)df_internal(stream)->info;
    return true;
}

bool ff_vive_df_release_info(uint64_t stream)
{
    FFStream *sti = df_internal(stream);
    av_freep(&sti->info->duration_error);
    av_freep(&sti->info);
    return true;
}

bool ff_vive_df_release_bsf(uint64_t stream)
{
    av_bsf_free(&df_internal(stream)->extract_extradata.bsf);
    return true;
}

bool ff_vive_df_has_io(uint64_t context, uint64_t *io)
{
    *io = (uintptr_t)df_context(context)->pb;
    return true;
}

bool ff_vive_df_report_io(uint64_t context, uint64_t count)
{
    AVFormatContext *ic = df_context(context);
    FFIOContext *ctx = ffiocontext(ic->pb);
    av_log(ic, AV_LOG_DEBUG, "After avformat_find_stream_info() pos: %"PRId64" bytes read:%"PRId64" seeks:%d frames:%d\n",
           avio_tell(ic->pb), ctx->bytes_read, ctx->seek_count, (int)count);
    return true;
}
