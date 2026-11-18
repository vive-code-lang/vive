/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "fields_abi.h"

static int has_decode_delay_been_guessed(AVStream *);
#include "fields_queue_host.h"

static AVStream *df_st(uint64_t s) { return (AVStream *)(uintptr_t)s; }
static AVPacket *df_pkt(uint64_t p) { return (AVPacket *)(uintptr_t)p; }
static AVFormatContext *df_fmt(uint64_t s) { return (AVFormatContext *)(uintptr_t)s; }
static AVCodecParserContext *df_pc(uint64_t p) { return (AVCodecParserContext *)(uintptr_t)p; }

bool ff_vive_df_context(uint64_t ctx, uint64_t *no_fill, uint64_t *ignore_dts, uint64_t *debug_ts)
{
    AVFormatContext *s = df_fmt(ctx);
    *no_fill = !!(s->flags & AVFMT_FLAG_NOFILLIN);
    *ignore_dts = !!(s->flags & AVFMT_FLAG_IGNDTS);
    *debug_ts = !!(s->debug & FF_FDEBUG_TS);
    return true;
}

bool ff_vive_df_no_timestamps(uint64_t ctx, uint64_t *yes)
{
    *yes = !!(df_fmt(ctx)->iformat->flags & AVFMT_NOTIMESTAMPS);
    return true;
}

bool ff_vive_df_media(uint64_t stream, uint64_t *media, uint64_t *h264, uint64_t *hevc, uint64_t *vvc)
{
    const AVCodecParameters *par = df_st(stream)->codecpar;
    *media = par->codec_type; *h264 = par->codec_id == AV_CODEC_ID_H264;
    *hevc = par->codec_id == AV_CODEC_ID_HEVC; *vvc = par->codec_id == AV_CODEC_ID_VVC;
    return true;
}

bool ff_vive_df_rates(uint64_t stream, uint64_t *rn, uint64_t *rd, uint64_t *an, uint64_t *ad, uint64_t *cn, uint64_t *cd, uint64_t *fields)
{
    AVStream *st = df_st(stream);
    FFStream *sti = ffstream(st);
    *rn = st->r_frame_rate.num; *rd = st->r_frame_rate.den;
    *an = st->avg_frame_rate.num; *ad = st->avg_frame_rate.den;
    *cn = sti->avctx->framerate.num; *cd = sti->avctx->framerate.den;
    *fields = sti->codec_desc && (sti->codec_desc->props & AV_CODEC_PROP_FIELDS);
    return true;
}

bool ff_vive_df_timebase(uint64_t stream, uint64_t *n, uint64_t *d)
{
    *n = df_st(stream)->time_base.num; *d = df_st(stream)->time_base.den;
    return true;
}

bool ff_vive_df_audio_state(uint64_t stream, uint64_t *inited, uint64_t *rate)
{
    *inited = ffstream(df_st(stream))->avctx_inited;
    *rate = df_st(stream)->codecpar->sample_rate;
    return true;
}

bool ff_vive_df_audio_decoder(uint64_t stream, uint64_t size, uint64_t *samples, uint64_t *rate)
{
    AVCodecContext *codec = ffstream(df_st(stream))->avctx;
    *samples = av_get_audio_frame_duration(codec, size); *rate = codec->sample_rate;
    return true;
}

bool ff_vive_df_audio_parameters(uint64_t stream, uint64_t size, uint64_t *samples)
{
    *samples = av_get_audio_frame_duration2(df_st(stream)->codecpar, size);
    return true;
}

bool ff_vive_df_parser(uint64_t parser, uint64_t *b_picture, uint64_t *repetitions, uint64_t *offset)
{
    const AVCodecParserContext *pc = df_pc(parser);
    *b_picture = pc->pict_type == AV_PICTURE_TYPE_B; *repetitions = pc->repeat_pict; *offset = pc->offset;
    return true;
}

bool ff_vive_df_delay_state(uint64_t stream, uint64_t *info, uint64_t *delay, uint64_t *decoded)
{
    const FFStream *sti = ffstream(df_st(stream));
    *info = !!sti->info; *delay = sti->avctx->has_b_frames; *decoded = sti->nb_decoded_frames;
    return true;
}

bool ff_vive_df_decoder_state(uint64_t stream, uint64_t *opened)
{
    AVCodecContext *codec = ffstream(df_st(stream))->avctx;
    av_assert0(codec->codec_id == AV_CODEC_ID_H264 || (codec->codec_id == AV_CODEC_ID_NONE && !avcodec_is_open(codec)));
    *opened = avcodec_is_open(codec);
    return true;
}

bool ff_vive_df_decoder_reorder(uint64_t stream, uint64_t *count)
{
#if CONFIG_H264_DECODER
    *count = avpriv_h264_has_num_reorder_frames(ffstream(df_st(stream))->avctx);
#else
    *count = UINT64_MAX;
#endif
    return true;
}

bool ff_vive_df_packet(uint64_t data, uint64_t *pts, uint64_t *dts, uint64_t *duration, uint64_t *size, uint64_t *index)
{
    AVPacket *p = df_pkt(data);
    *pts = p->pts; *dts = p->dts; *duration = p->duration; *size = p->size; *index = p->stream_index;
    return true;
}

bool ff_vive_df_write(uint64_t data, uint64_t pts, uint64_t dts, uint64_t duration)
{
    AVPacket *p = df_pkt(data);
    p->pts = pts; p->dts = dts; p->duration = duration;
    return true;
}

bool ff_vive_df_order(uint64_t stream, uint64_t *previous, uint64_t *ordered, uint64_t *misordered)
{
    FFStream *sti = ffstream(df_st(stream));
    *previous = sti->last_dts_for_order_check; *ordered = sti->dts_ordered; *misordered = sti->dts_misordered;
    return true;
}

bool ff_vive_df_set_order(uint64_t stream, uint64_t previous, uint64_t ordered, uint64_t misordered)
{
    FFStream *sti = ffstream(df_st(stream));
    sti->last_dts_for_order_check = previous; sti->dts_ordered = ordered; sti->dts_misordered = misordered;
    return true;
}

bool ff_vive_df_warn_order(uint64_t ctx, uint64_t dts, uint64_t previous, uint64_t misordered)
{
    av_log(df_fmt(ctx), misordered ? AV_LOG_DEBUG : AV_LOG_WARNING,
           "DTS %"PRIi64" < %"PRIi64" out of order\n", (int64_t)dts, (int64_t)previous);
    return true;
}

bool ff_vive_df_set_delay(uint64_t stream, uint64_t delay)
{
    ffstream(df_st(stream))->avctx->has_b_frames = delay;
    return true;
}

bool ff_vive_df_timestamp_info(uint64_t stream, uint64_t *current, uint64_t *bits, uint64_t *parse_offsets)
{
    AVStream *st = df_st(stream);
    *current = ffstream(st)->cur_dts; *bits = st->pts_wrap_bits;
    *parse_offsets = ffstream(st)->need_parsing == AVSTREAM_PARSE_TIMESTAMPS;
    return true;
}

bool ff_vive_df_format_names(uint64_t ctx, uint64_t *mov, uint64_t *flv)
{
    const char *name = df_fmt(ctx)->iformat->name;
    *mov = !strcmp(name, "mov,mp4,m4a,3gp,3g2,mj2"); *flv = !strcmp(name, "flv");
    return true;
}

bool ff_vive_df_invalid(uint64_t ctx, uint64_t dts)
{
    av_log(df_fmt(ctx), AV_LOG_DEBUG, "invalid dts/pts combination %"PRIi64"\n", (int64_t)dts);
    return true;
}

bool ff_vive_df_queues(uint64_t ctx, uint64_t *packet_head, uint64_t *parse_head)
{
    FormatContextInternal *fci = ff_fc_internal(df_fmt(ctx));
    *packet_head = (uintptr_t)fci->fc.packet_buffer.head; *parse_head = (uintptr_t)fci->parse_queue.head;
    return true;
}

bool ff_vive_df_initial_durations(uint64_t ctx, uint64_t stream, uint64_t index, uint64_t duration)
{
    update_initial_durations(df_fmt(ctx), df_st(stream), index, duration);
    return true;
}

bool ff_vive_df_initial_times(uint64_t ctx, uint64_t index, uint64_t dts, uint64_t pts, uint64_t data)
{
    update_initial_timestamps(df_fmt(ctx), index, dts, pts, df_pkt(data));
    return true;
}

bool ff_vive_df_ip(uint64_t stream, uint64_t *current, uint64_t *pts, uint64_t *duration)
{
    FFStream *sti = ffstream(df_st(stream));
    *current = sti->cur_dts; *pts = sti->last_IP_pts; *duration = sti->last_IP_duration;
    return true;
}

bool ff_vive_df_set_ip(uint64_t stream, uint64_t pts, uint64_t duration)
{
    FFStream *sti = ffstream(df_st(stream));
    sti->last_IP_pts = pts; sti->last_IP_duration = duration;
    return true;
}

bool ff_vive_df_set_current(uint64_t stream, uint64_t current)
{
    ffstream(df_st(stream))->cur_dts = current;
    return true;
}

bool ff_vive_df_intra(uint64_t stream, uint64_t *yes)
{
    *yes = ff_is_intra_only(df_st(stream)->codecpar->codec_id);
    return true;
}

bool ff_vive_df_key(uint64_t data)
{
    df_pkt(data)->flags |= AV_PKT_FLAG_KEY;
    return true;
}

bool ff_vive_df_trace_input(uint64_t ctx, uint64_t stream, uint64_t parser, uint64_t data, uint64_t delayed, uint64_t delay, uint64_t single)
{
    AVPacket *p = df_pkt(data);
    av_log(df_fmt(ctx), AV_LOG_DEBUG, "IN delayed:%d pts:%s, dts:%s cur_dts:%s st:%d pc:%p duration:%"PRId64" delay:%d onein_oneout:%d\n",
           (int)delayed, av_ts2str(p->pts), av_ts2str(p->dts), av_ts2str(ffstream(df_st(stream))->cur_dts),
           p->stream_index, df_pc(parser), p->duration, (int)delay, (int)single);
    return true;
}

bool ff_vive_df_trace_output(uint64_t ctx, uint64_t stream, uint64_t data, uint64_t delayed, uint64_t delay)
{
    AVPacket *p = df_pkt(data);
    AVStream *st = df_st(stream);
    av_log(df_fmt(ctx), AV_LOG_DEBUG, "OUTdelayed:%d/%d pts:%s, dts:%s cur_dts:%s st:%d (%d)\n",
           (int)delayed, (int)delay, av_ts2str(p->pts), av_ts2str(p->dts), av_ts2str(ffstream(st)->cur_dts), st->index, st->id);
    return true;
}

bool ff_vive_df_insert(uint64_t stream, uint64_t delay, uint64_t pts)
{
    dmq_insert_pts(ffstream(df_st(stream))->pts_buffer, delay, pts);
    return true;
}

bool ff_vive_df_select(uint64_t stream, uint64_t dts, uint64_t *result)
{
    *result = select_from_pts_buffer(df_st(stream), ffstream(df_st(stream))->pts_buffer, dts);
    return true;
}

static void compute_frame_duration(AVFormatContext *s, int *num, int *den, AVStream *st, AVCodecParserContext *pc, AVPacket *pkt)
{
    uint64_t n, d;
    av_assert0(vive_demux_fields_frame_duration((uintptr_t)s, (uintptr_t)st, (uintptr_t)pc, (uintptr_t)pkt, &n, &d));
    *num = n; *den = d;
}

static int has_decode_delay_been_guessed(AVStream *st)
{
    uint64_t guessed;
    av_assert0(vive_demux_fields_delay_guessed((uintptr_t)st, &guessed));
    return guessed;
}

static void compute_pkt_fields(AVFormatContext *s, AVStream *st, AVCodecParserContext *pc,
                               AVPacket *pkt, int64_t next_dts, int64_t next_pts)
{
    av_assert0(vive_demux_fields_compute((uintptr_t)s, (uintptr_t)st, (uintptr_t)pc,
                                        (uintptr_t)pkt, next_dts, next_pts));
}

static int64_t ts_to_samples(AVStream *st, int64_t ts)
{
    uint64_t samples;
    av_assert0(vive_demux_fields_ts_samples((uintptr_t)st, ts, &samples));
    return samples;
}
