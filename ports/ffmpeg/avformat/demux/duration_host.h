/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "duration_abi.h"

static AVFormatContext *du_ctx(uint64_t p) { return (AVFormatContext *)(uintptr_t)p; }
static AVStream *du_st(uint64_t p) { return (AVStream *)(uintptr_t)p; }
static AVProgram *du_program(uint64_t p) { return (AVProgram *)(uintptr_t)p; }
static AVPacket *du_packet(uint64_t p) { return (AVPacket *)(uintptr_t)p; }

bool ff_vive_du_format(uint64_t ctx, uint64_t *fmt, uint64_t *io, uint64_t *flags)
{
    const AVFormatContext *s = du_ctx(ctx);
    *fmt = (uintptr_t)s->iformat;
    *io = (uintptr_t)s->pb;
    *flags = s->iformat->flags;
    return true;
}

bool ff_vive_du_seekable(uint64_t io, uint64_t *flags)
{
    *flags = ((AVIOContext *)(uintptr_t)io)->seekable;
    return true;
}

bool ff_vive_du_size(uint64_t io, uint64_t *size)
{
    *size = avio_size((AVIOContext *)(uintptr_t)io);
    return true;
}

bool ff_vive_du_global_times(uint64_t ctx, uint64_t *start, uint64_t *duration, uint64_t *rate)
{
    AVFormatContext *s = du_ctx(ctx);
    *start = s->start_time;
    *duration = s->duration;
    *rate = s->bit_rate;
    return true;
}

bool ff_vive_du_global_start(uint64_t ctx, uint64_t start)
{
    du_ctx(ctx)->start_time = (int64_t)start;
    return true;
}

bool ff_vive_du_global_duration(uint64_t ctx, uint64_t duration)
{
    du_ctx(ctx)->duration = (int64_t)duration;
    return true;
}

bool ff_vive_du_global_rate(uint64_t ctx, uint64_t rate)
{
    du_ctx(ctx)->bit_rate = (int64_t)rate;
    return true;
}

bool ff_vive_du_stream_times(uint64_t stream, uint64_t *start, uint64_t *duration, uint64_t *num, uint64_t *den, uint64_t *kind)
{
    const AVStream *st = du_st(stream);
    *start = st->start_time;
    *duration = st->duration;
    *num = st->time_base.num;
    *den = st->time_base.den;
    *kind = st->codecpar->codec_type;
    return true;
}

bool ff_vive_du_stream_start(uint64_t stream, uint64_t start)
{
    du_st(stream)->start_time = (int64_t)start;
    return true;
}

bool ff_vive_du_stream_duration(uint64_t stream, uint64_t duration)
{
    du_st(stream)->duration = (int64_t)duration;
    return true;
}

bool ff_vive_du_next_program(uint64_t ctx, uint64_t prev, uint64_t index, uint64_t *program)
{
    *program = (uintptr_t)av_find_program_from_stream(du_ctx(ctx), du_program(prev), index);
    return true;
}

bool ff_vive_du_program_count(uint64_t ctx, uint64_t *count)
{
    *count = du_ctx(ctx)->nb_programs;
    return true;
}

bool ff_vive_du_program_at(uint64_t ctx, uint64_t index, uint64_t *program)
{
    *program = (uintptr_t)du_ctx(ctx)->programs[index];
    return true;
}

bool ff_vive_du_program_times(uint64_t program, uint64_t *start, uint64_t *end)
{
    AVProgram *p = du_program(program);
    *start = p->start_time;
    *end = p->end_time;
    return true;
}

bool ff_vive_du_program_start(uint64_t program, uint64_t start)
{
    du_program(program)->start_time = (int64_t)start;
    return true;
}

bool ff_vive_du_program_end(uint64_t program, uint64_t end)
{
    du_program(program)->end_time = (int64_t)end;
    return true;
}

bool ff_vive_du_rates(uint64_t stream, uint64_t *rate, uint64_t *decoder, uint64_t *frames)
{
    AVStream *st = du_st(stream);
    *rate = st->codecpar->bit_rate;
    *decoder = ffstream(st)->avctx->bit_rate;
    *frames = ffstream(st)->codec_info_nb_frames;
    return true;
}

bool ff_vive_du_stream_rate(uint64_t stream, uint64_t rate)
{
    du_st(stream)->codecpar->bit_rate = (int64_t)rate;
    return true;
}

bool ff_vive_du_data_offset(uint64_t ctx, uint64_t *offset)
{
    *offset = ffformatcontext(du_ctx(ctx))->data_offset;
    return true;
}

bool ff_vive_du_pts_options(uint64_t ctx, uint64_t *size, uint64_t *skip, uint64_t *again, uint64_t *packet)
{
    AVFormatContext *s = du_ctx(ctx);
    *size = s->duration_probesize;
    *skip = s->skip_estimate_duration_from_pts;
    *again = AVERROR(EAGAIN);
    *packet = (uintptr_t)ffformatcontext(s)->pkt;
    return true;
}

bool ff_vive_du_flush(uint64_t ctx)
{
    ff_flush_packet_queue(du_ctx(ctx));
    return true;
}

bool ff_vive_du_parse_state(uint64_t stream, uint64_t *first, uint64_t *parser)
{
    const FFStream *sti = cffstream(du_st(stream));
    *first = sti->first_dts;
    *parser = (uintptr_t)sti->parser;
    return true;
}

bool ff_vive_du_close_parser(uint64_t stream, uint64_t parser)
{
    av_parser_close((AVCodecParserContext *)(uintptr_t)parser);
    ffstream(du_st(stream))->parser = NULL;
    return true;
}

bool ff_vive_du_skip_changes(uint64_t ctx, uint64_t skip)
{
    av_opt_set_int(du_ctx(ctx), "skip_changes", skip, AV_OPT_SEARCH_CHILDREN);
    return true;
}

bool ff_vive_du_seek(uint64_t ctx, uint64_t pos)
{
    avio_seek(du_ctx(ctx)->pb, (int64_t)pos, SEEK_SET);
    return true;
}

bool ff_vive_du_read(uint64_t ctx, uint64_t packet, uint64_t *status)
{
    *status = ff_read_packet(du_ctx(ctx), du_packet(packet));
    return true;
}

bool ff_vive_du_packet_times(uint64_t packet, uint64_t *index, uint64_t *pts, uint64_t *duration, uint64_t *size)
{
    const AVPacket *p = du_packet(packet);
    *index = p->stream_index;
    *pts = p->pts;
    *duration = p->duration;
    *size = p->size;
    return true;
}

bool ff_vive_du_frame_time(uint64_t ctx, uint64_t stream, uint64_t packet, uint64_t *num, uint64_t *den)
{
    int n, d;
    AVStream *st = du_st(stream);
    compute_frame_duration(du_ctx(ctx), &n, &d, st, ffstream(st)->parser, du_packet(packet));
    *num = n;
    *den = d;
    return true;
}

bool ff_vive_du_packet_duration(uint64_t packet, uint64_t duration)
{
    du_packet(packet)->duration = (int64_t)duration;
    return true;
}

bool ff_vive_du_unref(uint64_t packet)
{
    av_packet_unref(du_packet(packet));
    return true;
}

bool ff_vive_du_last_duration(uint64_t stream, uint64_t *duration)
{
    *duration = ffstream(du_st(stream))->info->last_duration;
    return true;
}

bool ff_vive_du_set_last(uint64_t stream, uint64_t duration)
{
    ffstream(du_st(stream))->info->last_duration = (int64_t)duration;
    return true;
}

bool ff_vive_du_reset_timestamps(uint64_t stream, uint64_t missing, uint64_t *count)
{
    FFStream *sti = ffstream(du_st(stream));
    sti->cur_dts = sti->first_dts;
    sti->last_IP_pts = sti->last_dts_for_order_check = (int64_t)missing;
    *count = FF_ARRAY_ELEMS(sti->pts_buffer);
    return true;
}

bool ff_vive_du_reorder_time(uint64_t stream, uint64_t index, uint64_t stamp)
{
    ffstream(du_st(stream))->pts_buffer[index] = (int64_t)stamp;
    return true;
}

bool ff_vive_du_set_method(uint64_t ctx, uint64_t method)
{
    du_ctx(ctx)->duration_estimation_method = method;
    return true;
}

bool ff_vive_du_method(uint64_t ctx, uint64_t *method)
{
    *method = du_ctx(ctx)->duration_estimation_method;
    return true;
}

bool ff_vive_du_outlier(uint64_t ctx, uint64_t field, uint64_t stamp)
{
    const char *messages[] = {
        "Ignoring outlier non primary stream starttime %f\n",
        "Ignoring outlier non primary stream endtime %f\n",
        "Ignoring outlier non primary stream duration %f\n"
    };
    av_log(du_ctx(ctx), AV_LOG_VERBOSE, messages[field], (int64_t)stamp / (float)AV_TIME_BASE);
    return true;
}

bool ff_vive_du_no_start(uint64_t ctx, uint64_t index)
{
    av_log(du_ctx(ctx), AV_LOG_WARNING, "start time for stream %d is not set in estimate_timings_from_pts\n", (int)index);
    return true;
}

bool ff_vive_du_skipped(uint64_t ctx)
{
    av_log(du_ctx(ctx), AV_LOG_INFO, "Skipping duration calculation in estimate_timings_from_pts\n");
    return true;
}

bool ff_vive_du_no_pts(uint64_t ctx, uint64_t index)
{
    av_log(du_ctx(ctx), AV_LOG_WARNING, "stream %d : no PTS found at end of file, duration not set\n", (int)index);
    return true;
}

bool ff_vive_du_no_ts(uint64_t ctx, uint64_t index)
{
    av_log(du_ctx(ctx), AV_LOG_WARNING, "stream %d : no TS found at start of file, duration not set\n", (int)index);
    return true;
}

bool ff_vive_du_rate_warning(uint64_t ctx)
{
    av_log(du_ctx(ctx), AV_LOG_WARNING, "Estimating duration from bitrate, this may be inaccurate\n");
    return true;
}

bool ff_vive_du_log_stream(uint64_t ctx, uint64_t stream, uint64_t index)
{
    AVStream *st = du_st(stream);
    av_log(du_ctx(ctx), AV_LOG_TRACE, "stream %u: start_time: %s duration: %s\n", (unsigned)index,
           av_ts2timestr(st->start_time, &st->time_base), av_ts2timestr(st->duration, &st->time_base));
    return true;
}

bool ff_vive_du_log_format(uint64_t ctx, const uint8_t *label, size_t length)
{
    AVFormatContext *s = du_ctx(ctx);
    char method[sizeof("bit rate")];
    memcpy(method, label, length);
    method[length] = 0;
    av_log(s, AV_LOG_TRACE, "format: start_time: %s duration: %s (estimate from %s) bitrate=%"PRId64" kb/s\n",
           av_ts2timestr(s->start_time, &AV_TIME_BASE_Q), av_ts2timestr(s->duration, &AV_TIME_BASE_Q),
           method, s->bit_rate / 1000);
    return true;
}

static void estimate_timings(AVFormatContext *s, int64_t old_offset)
{
    vive_demux_duration_estimate((uintptr_t)s, (uint64_t)old_offset);
}
