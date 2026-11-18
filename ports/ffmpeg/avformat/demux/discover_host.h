/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "discover_abi.h"

typedef struct DemuxStreamDiscovery {
    AVDictionary **options;
    DemuxDecoderOptions decoder;
} DemuxStreamDiscovery;

static AVFormatContext *ds_ctx(uint64_t context) { return (AVFormatContext *)(uintptr_t)context; }
static AVStream *ds_st(uint64_t stream) { return (AVStream *)(uintptr_t)stream; }
static FFStream *ds_fst(uint64_t stream) { return ffstream(ds_st(stream)); }
static AVPacket *ds_pkt(uint64_t packet) { return (AVPacket *)(uintptr_t)packet; }
static DemuxStreamDiscovery *ds_job(uint64_t job) { return (DemuxStreamDiscovery *)(uintptr_t)job; }

bool ff_vive_dp_clock(uint64_t packet, uint64_t *index, uint64_t *pts, uint64_t *dts, uint64_t *duration)
{
    AVPacket *p = ds_pkt(packet);
    *index = p->stream_index;
    *pts = p->pts;
    *dts = p->dts;
    *duration = p->duration;
    return true;
}

bool ff_vive_dp_stream(uint64_t stream, uint64_t *kind, uint64_t *start, uint64_t *frames)
{
    AVStream *st = ds_st(stream);
    *kind = ffstream(st)->avctx->codec_type;
    *start = st->start_time;
    *frames = ffstream(st)->codec_info_nb_frames;
    return true;
}

bool ff_vive_dp_samples(uint64_t stream, uint64_t *first, uint64_t *first_index, uint64_t *last, uint64_t *last_index)
{
    FFStreamInfo *info = ds_fst(stream)->info;
    *first = info->fps_first_dts;
    *first_index = info->fps_first_dts_idx;
    *last = info->fps_last_dts;
    *last_index = info->fps_last_dts_idx;
    return true;
}

bool ff_vive_dp_first(uint64_t stream, uint64_t stamp, uint64_t index)
{
    FFStreamInfo *info = ds_fst(stream)->info;
    info->fps_first_dts = stamp;
    info->fps_first_dts_idx = index;
    return true;
}

bool ff_vive_dp_last(uint64_t stream, uint64_t stamp, uint64_t index)
{
    FFStreamInfo *info = ds_fst(stream)->info;
    info->fps_last_dts = stamp;
    info->fps_last_dts_idx = index;
    return true;
}

bool ff_vive_dp_reset(uint64_t stream)
{
    FFStreamInfo *info = ds_fst(stream)->info;
    info->fps_first_dts = info->fps_last_dts = AV_NOPTS_VALUE;
    return true;
}

bool ff_vive_dp_span(uint64_t stream, uint64_t *measured, uint64_t *fields, uint64_t *num, uint64_t *den, uint64_t *avg_num, uint64_t *avg_den)
{
    AVStream *st = ds_st(stream);
    FFStreamInfo *info = ffstream(st)->info;
    *measured = info->codec_info_duration;
    *fields = info->codec_info_duration_fields;
    *num = st->time_base.num;
    *den = st->time_base.den;
    *avg_num = st->avg_frame_rate.num;
    *avg_den = st->avg_frame_rate.den;
    return true;
}

bool ff_vive_dp_accumulate(uint64_t stream, uint64_t measured)
{
    ds_fst(stream)->info->codec_info_duration = measured;
    return true;
}

bool ff_vive_dp_field_mode(uint64_t stream, uint64_t *parser, uint64_t *parsing, uint64_t *desc)
{
    FFStream *sti = ds_fst(stream);
    *parser = (uintptr_t)sti->parser;
    *parsing = sti->need_parsing;
    *desc = sti->codec_desc && (sti->codec_desc->props & AV_CODEC_PROP_FIELDS);
    return true;
}

bool ff_vive_dp_repeat(uint64_t parser, uint64_t *repeat_pict)
{
    *repeat_pict = ((const AVCodecParserContext *)(uintptr_t)parser)->repeat_pict;
    return true;
}

bool ff_vive_dp_fields(uint64_t stream, uint64_t increment)
{
    ds_fst(stream)->info->codec_info_duration_fields += (int)increment;
    return true;
}

bool ff_vive_dp_log_clock(uint64_t context, uint64_t stream, uint64_t nonincreasing, uint64_t stamp)
{
    AVStream *st = ds_st(stream);
    FFStream *sti = ffstream(st);
    const char *format = nonincreasing
        ? "Non-increasing DTS in stream %d: packet %d with DTS %"PRId64", packet %d with DTS %"PRId64"\n"
        : "DTS discontinuity in stream %d: packet %d with DTS %"PRId64", packet %d with DTS %"PRId64"\n";
    av_log(ds_ctx(context), nonincreasing ? AV_LOG_DEBUG : AV_LOG_WARNING, format, st->index,
           sti->info->fps_last_dts_idx, sti->info->fps_last_dts, sti->codec_info_nb_frames, (int64_t)stamp);
    return true;
}

bool ff_vive_dp_log_limit(uint64_t context, uint64_t index, uint64_t limit, uint64_t time)
{
    av_log(ds_ctx(context), AV_LOG_VERBOSE, "max_analyze_duration %"PRId64" reached at %"PRId64" microseconds st:%d\n",
           (int64_t)limit, (int64_t)time, (int)index);
    return true;
}

bool ff_vive_ds_start(uint64_t context, uint64_t *offset, uint64_t *count, uint64_t *analyze, uint64_t *budget, uint64_t *packet)
{
    AVFormatContext *s = ds_ctx(context);
    *offset = avio_tell(s->pb);
    *count = s->nb_streams;
    *analyze = s->max_analyze_duration;
    *budget = s->probesize;
    *packet = (uintptr_t)ffformatcontext(s)->pkt;
    return true;
}

bool ff_vive_ds_format(uint64_t context, uint64_t *format, uint64_t *flags, uint64_t *fmtflags, uint64_t *ctxflags, uint64_t *missing)
{
    AVFormatContext *s = ds_ctx(context);
    *format = (uintptr_t)s->iformat;
    *flags = s->flags;
    *fmtflags = s->iformat->flags;
    *ctxflags = s->ctx_flags;
    *missing = ffformatcontext(s)->missing_streams;
    return true;
}

bool ff_vive_ds_skip_clear(uint64_t context, uint64_t enabled)
{
    av_opt_set_int(ds_ctx(context), "skip_clear", enabled, AV_OPT_SEARCH_CHILDREN);
    return true;
}

bool ff_vive_ds_log_before(uint64_t context)
{
    AVFormatContext *s = ds_ctx(context);
    if (s->pb) {
        FFIOContext *io = ffiocontext(s->pb);
        av_log(s, AV_LOG_DEBUG, "Before avformat_find_stream_info() pos: %"PRId64" bytes read:%"PRId64" seeks:%d nb_streams:%d\n",
               avio_tell(s->pb), io->bytes_read, io->seek_count, s->nb_streams);
    }
    return true;
}

bool ff_vive_ds_input(uint64_t stream, uint64_t *parser, uint64_t *mode, uint64_t *request, uint64_t *id, uint64_t *kind)
{
    AVStream *st = ds_st(stream);
    FFStream *sti = ffstream(st);
    *parser = (uintptr_t)sti->parser;
    *mode = sti->need_parsing;
    *request = sti->request_probe;
    *id = st->codecpar->codec_id;
    *kind = st->codecpar->codec_type;
    return true;
}

bool ff_vive_ds_parser(uint64_t stream, uint64_t id, uint64_t *parser)
{
    FFStream *sti = ds_fst(stream);
    sti->parser = av_parser_init(id);
    *parser = (uintptr_t)sti->parser;
    return true;
}

bool ff_vive_ds_complete(uint64_t parser)
{
    ((AVCodecParserContext *)(uintptr_t)parser)->flags |= PARSER_FLAG_COMPLETE_FRAMES;
    return true;
}

bool ff_vive_ds_codec_ts(uint64_t parser)
{
    ((AVCodecParserContext *)(uintptr_t)parser)->flags |= PARSER_FLAG_USE_CODEC_TS;
    return true;
}

bool ff_vive_ds_log_parser(uint64_t context, uint64_t id)
{
    av_log(ds_ctx(context), AV_LOG_VERBOSE, "parser not found for codec %s, packets or times may be invalid.\n",
           avcodec_get_name(id));
    return true;
}

bool ff_vive_ds_initialized(uint64_t stream, uint64_t *yes)
{
    *yes = ds_fst(stream)->avctx_inited;
    return true;
}

bool ff_vive_ds_mark(uint64_t stream)
{
    ds_fst(stream)->avctx_inited = 1;
    return true;
}

bool ff_vive_ds_opts(uint64_t job, uint64_t index, uint64_t *opts)
{
    AVDictionary **table = ds_job(job)->options;
    *opts = table ? (uintptr_t)&table[index] : 0;
    return true;
}

bool ff_vive_ds_scope(uint64_t job, uint64_t opts, uint64_t *handle)
{
    DemuxDecoderOptions *d = &ds_job(job)->decoder;
    *d = (DemuxDecoderOptions){ .options = (AVDictionary **)(uintptr_t)opts };
    *handle = (uintptr_t)d;
    return true;
}

bool ff_vive_ds_has_codec(uint64_t stream, uint64_t *codec)
{
    *codec = (uintptr_t)ds_fst(stream)->avctx->codec;
    return true;
}

bool ff_vive_ds_log_open(uint64_t context)
{
    av_log(ds_ctx(context), AV_LOG_WARNING, "Failed to open codec in avformat_find_stream_info\n");
    return true;
}

bool ff_vive_ds_limits(uint64_t context, uint64_t *fps, uint64_t *max_ts)
{
    AVFormatContext *s = ds_ctx(context);
    *fps = s->fps_probe_size;
    *max_ts = s->max_ts_probe;
    return true;
}

bool ff_vive_ds_unreliable(uint64_t context, uint64_t stream, uint64_t *yes)
{
    *yes = tb_unreliable(ds_ctx(context), ds_st(stream));
    return true;
}

bool ff_vive_ds_rates(uint64_t stream, uint64_t *rate, uint64_t *avg, uint64_t *count, uint64_t *fields, uint64_t *frames, uint64_t *disposition)
{
    AVStream *st = ds_st(stream);
    FFStream *sti = ffstream(st);
    *rate = st->r_frame_rate.num;
    *avg = st->avg_frame_rate.num;
    *count = sti->info->duration_count;
    *fields = sti->info->codec_info_duration_fields;
    *frames = sti->codec_info_nb_frames;
    *disposition = st->disposition;
    return true;
}

bool ff_vive_ds_delay_state(uint64_t stream, uint64_t *evidence, uint64_t *bframes, uint64_t *first, uint64_t *extra)
{
    FFStream *sti = ds_fst(stream);
    *evidence = sti->info->frame_delay_evidence;
    *bframes = sti->avctx->has_b_frames;
    *first = sti->first_dts;
    *extra = (uintptr_t)sti->avctx->extradata;
    return true;
}

bool ff_vive_ds_interrupt(uint64_t context, uint64_t *yes)
{
    *yes = ff_check_interrupt(&ds_ctx(context)->interrupt_callback);
    return true;
}

bool ff_vive_ds_log_interrupt(uint64_t context)
{
    av_log(ds_ctx(context), AV_LOG_DEBUG, "interrupted\n");
    return true;
}

bool ff_vive_ds_log_complete(uint64_t context)
{
    av_log(ds_ctx(context), AV_LOG_DEBUG, "All info found\n");
    return true;
}

bool ff_vive_ds_log_budget(uint64_t context, uint64_t budget)
{
    av_log(ds_ctx(context), AV_LOG_DEBUG, "Probe buffer size limit of %"PRId64" bytes reached\n", (int64_t)budget);
    return true;
}

bool ff_vive_ds_log_rate(uint64_t context, uint64_t index)
{
    av_log(ds_ctx(context), AV_LOG_WARNING, "Stream #%d: not enough frames to estimate rate; consider increasing probesize\n", (int)index);
    return true;
}

bool ff_vive_ds_read(uint64_t context, uint64_t packet, uint64_t *status)
{
    *status = read_frame_internal(ds_ctx(context), ds_pkt(packet));
    return true;
}

bool ff_vive_ds_queue(uint64_t context, uint64_t packet, uint64_t *status, uint64_t *tail)
{
    PacketList *queue = &ffformatcontext(ds_ctx(context))->packet_buffer;
    int err = avpriv_packet_list_put(queue, ds_pkt(packet), NULL, 0);
    *status = err;
    *tail = err < 0 ? 0 : (uintptr_t)&queue->tail->pkt;
    return true;
}

bool ff_vive_ds_add_rate(uint64_t context, uint64_t stream, uint64_t dts)
{
#if FF_API_R_FRAME_RATE
    ff_rfps_add_frame(ds_ctx(context), ds_st(stream), (int64_t)dts);
#endif
    return true;
}

bool ff_vive_ds_delay_evidence(uint64_t stream)
{
    ds_fst(stream)->info->frame_delay_evidence = 1;
    return true;
}

bool ff_vive_ds_internal(uint64_t context, uint64_t *internal)
{
    *internal = (uintptr_t)ffformatcontext(ds_ctx(context));
    return true;
}

bool ff_vive_ds_inc(uint64_t stream)
{
    ds_fst(stream)->codec_info_nb_frames++;
    return true;
}

bool ff_vive_ds_private_whitelist(uint64_t scope, uint64_t whitelist)
{
    av_dict_set(&ci_job(scope)->temporary, "codec_whitelist", (const char *)(uintptr_t)whitelist, 0);
    return true;
}

bool ff_vive_ds_free_private(uint64_t scope)
{
    av_dict_free(&ci_job(scope)->temporary);
    return true;
}

bool ff_vive_ds_queued(uint64_t context, uint64_t *packets)
{
    *packets = (uintptr_t)ffformatcontext(ds_ctx(context))->packet_buffer.head;
    return true;
}

bool ff_vive_ds_reorder(uint64_t context, uint64_t index, uint64_t head)
{
    update_dts_from_pts(ds_ctx(context), index, (PacketListEntry *)(uintptr_t)head);
    return true;
}

bool ff_vive_ds_log_decode(uint64_t context, uint64_t index)
{
    av_log(ds_ctx(context), AV_LOG_INFO, "decoding for stream %d failed\n", (int)index);
    return true;
}

bool ff_vive_ds_calculate(uint64_t context)
{
    ff_rfps_calculate(ds_ctx(context));
    return true;
}

bool ff_vive_ds_finish(uint64_t context, uint64_t offset, uint64_t budget, uint64_t ret, uint64_t *status)
{
    av_assert0(vive_demux_finish_finish(context, offset, budget, ret, status));
    return true;
}

bool ff_vive_ds_cleanup(uint64_t context, uint64_t ret, uint64_t count, uint64_t *status)
{
    av_assert0(vive_demux_finish_cleanup(context, ret, count, status));
    return true;
}

bool ff_vive_ds_errors(uint64_t *interrupted, uint64_t *again)
{
    *interrupted = AVERROR_EXIT;
    *again = AVERROR(EAGAIN);
    return true;
}

int avformat_find_stream_info(AVFormatContext *ic, AVDictionary **options)
{
    DemuxStreamDiscovery discovery = { .options = options };
    uint64_t status;
    bool ok = vive_demux_discover_stream_info((uintptr_t)ic, (uintptr_t)&discovery, &status);
    av_assert0(ok);
    return (int)status;
}
