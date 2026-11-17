/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked input setup. */

bool vip_seek(uint64_t demux, uint64_t *code)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    AVFormatContext *ctx = d->f.ctx;
    *code = avformat_seek_file(ctx, -1, INT64_MIN, ctx->start_time, ctx->start_time, 0);
    return true;
}

bool vip_loop_state(uint64_t demux, uint64_t end, uint64_t *greatest, uint64_t *least, uint64_t *final, uint64_t *loops)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    *greatest = d->max_pts.ts;
    *least = d->min_pts.ts;
    *final = ((const Timestamp *)(uintptr_t)end)->ts;
    *loops = d->loop;
    return true;
}

bool vip_compare_end(uint64_t demux, uint64_t end, uint64_t *order)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    const Timestamp *t = (const Timestamp *)(uintptr_t)end;
    *order = av_compare_ts(d->max_pts.ts, d->max_pts.tb, t->ts, t->tb);
    return true;
}

bool vip_set_end(uint64_t demux, uint64_t end)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    d->max_pts = *(const Timestamp *)(uintptr_t)end;
    return true;
}

bool vip_loop_min(uint64_t demux, uint64_t least, uint64_t *scaled)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    *scaled = av_rescale_q((int64_t)least, d->min_pts.tb, d->max_pts.tb);
    return true;
}

bool vip_loop_duration(uint64_t demux, uint64_t value)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    d->duration.ts = (int64_t)value;
    return true;
}

bool vip_loop_base(uint64_t demux)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    d->duration.tb = d->max_pts.tb;
    return true;
}

bool vip_loop_count(uint64_t demux, uint64_t loops)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    d->loop = (int)loops;
    return true;
}

bool vip_dts_state(uint64_t stream, uint64_t packet, uint64_t *seen, uint64_t *estimate, uint64_t *next, uint64_t *pts, uint64_t *dts, uint64_t *duration, uint64_t *kind)
{
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    *seen = ds->saw_first_ts;
    *estimate = ds->dts;
    *next = ds->next_dts;
    *pts = pkt->pts;
    *dts = pkt->dts;
    *duration = pkt->duration;
    *kind = ds->ist.par->codec_type;
    return true;
}

bool vip_delayed_start(uint64_t stream, uint64_t *start)
{
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    InputStream *ist = &ds->ist;
    *start = ist->st->avg_frame_rate.num ? (int64_t)(-ist->par->video_delay * AV_TIME_BASE / av_q2d(ist->st->avg_frame_rate)) : 0;
    return true;
}

bool vip_packet_us(uint64_t packet, uint64_t value, uint64_t *scaled)
{
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    *scaled = av_rescale_q((int64_t)value, pkt->time_base, AV_TIME_BASE_Q);
    return true;
}

bool vip_first_dts(uint64_t stream, uint64_t value)
{
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    ds->first_dts = (int64_t)value;
    ds->saw_first_ts = 1;
    return true;
}

bool vip_audio_clock(uint64_t stream, uint64_t *size, uint64_t *rate)
{
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    *size = ds->ist.par->frame_size;
    *rate = ds->ist.par->sample_rate;
    return true;
}

bool vip_audio_duration(uint64_t packet)
{
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    av_assert1(pkt->duration >= 0);
    (void)pkt;
    return true;
}

bool vip_video_clock(uint64_t stream, uint64_t *forced, uint64_t *nominal)
{
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    *forced = ds->ist.framerate.num;
    *nominal = ds->ist.par->framerate.num;
    return true;
}

bool vip_frame_ticks(uint64_t stream, uint64_t us, uint64_t *frames)
{
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    *frames = av_rescale_q((int64_t)us, AV_TIME_BASE_Q, av_inv_q(ds->ist.framerate));
    return true;
}

bool vip_frame_us(uint64_t stream, uint64_t frames, uint64_t *us)
{
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    *us = av_rescale_q((int64_t)frames, av_inv_q(ds->ist.framerate), AV_TIME_BASE_Q);
    return true;
}

bool vip_field_parser(uint64_t stream, uint64_t *eligible)
{
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    *eligible = ds->codec_desc && (ds->codec_desc->props & AV_CODEC_PROP_FIELDS) && av_stream_get_parser(ds->ist.st);
    return true;
}

bool vip_repeated_fields(uint64_t stream, uint64_t *n)
{
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    *n = av_stream_get_parser(ds->ist.st)->repeat_pict;
    return true;
}

bool vip_field_us(uint64_t stream, uint64_t fields, uint64_t *us)
{
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    AVRational rate = av_mul_q(ds->ist.par->framerate, (AVRational){2, 1});
    *us = av_rescale_q((int64_t)fields, av_inv_q(rate), AV_TIME_BASE_Q);
    return true;
}

bool vip_publish_dts(uint64_t stream, uint64_t frame, uint64_t current, uint64_t next)
{
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    ds->dts = (int64_t)current;
    ds->next_dts = (int64_t)next;
    ((FrameData *)(uintptr_t)frame)->dts_est = ds->dts;
    return true;
}

bool vip_begin_fix(uint64_t demux, uint64_t packet, uint64_t *stream, uint64_t *start, uint64_t *done, uint64_t *bits, uint64_t *pts, uint64_t *dts, uint64_t *offset)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    InputStream *ist = d->f.streams[pkt->stream_index];
    DemuxStream *ds = ds_from_ist(ist);
    pkt->time_base = ist->st->time_base;
    *stream = (uintptr_t)ds;
    *start = d->f.start_time_effective;
    *done = ds->wrap_correction_done;
    *bits = ist->st->pts_wrap_bits;
    *pts = pkt->pts;
    *dts = pkt->dts;
    *offset = d->f.ts_offset;
    return true;
}

bool vip_debug_stamp(uint64_t demux, uint64_t packet, uint64_t stage)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    InputStream *ist = d->f.streams[pkt->stream_index];
    av_log(ist, AV_LOG_INFO, "%s -> ist_index:%d:%d type:%s "
           "pkt_pts:%s pkt_pts_time:%s pkt_dts:%s pkt_dts_time:%s duration:%s duration_time:%s\n",
           stage ? "demuxer+tsfixup" : "demuxer", d->f.index, pkt->stream_index,
           av_get_media_type_string(ist->st->codecpar->codec_type),
           av_ts2str(pkt->pts), av_ts2timestr(pkt->pts, &pkt->time_base),
           av_ts2str(pkt->dts), av_ts2timestr(pkt->dts, &pkt->time_base),
           av_ts2str(pkt->duration), av_ts2timestr(pkt->duration, &pkt->time_base));
    return true;
}

bool vip_from_us(uint64_t packet, uint64_t value, uint64_t *scaled)
{
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    *scaled = av_rescale_q((int64_t)value, AV_TIME_BASE_Q, pkt->time_base);
    return true;
}

bool vip_wrap_done(uint64_t stream, uint64_t value)
{
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    ds->wrap_correction_done = (int)value;
    return true;
}

bool vip_scale(uint64_t stream, uint64_t value, uint64_t *scaled)
{
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    int64_t timestamp = (int64_t)value;
    timestamp *= ds->ts_scale;
    *scaled = timestamp;
    return true;
}

bool vip_loop_offset(uint64_t demux, uint64_t packet, uint64_t *duration, uint64_t *prefer_audio, uint64_t *width)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    *duration = av_rescale_q(d->duration.ts, d->duration.tb, pkt->time_base);
    *prefer_audio = d->have_audio_dec;
    *width = pkt->duration;
    return true;
}

bool vip_bounds(uint64_t demux, uint64_t *largest, uint64_t *smallest)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    *largest = d->max_pts.ts;
    *smallest = d->min_pts.ts;
    return true;
}

bool vip_compare_bound(uint64_t demux, uint64_t packet, uint64_t value, uint64_t choose_max, uint64_t *order)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    const Timestamp *t = choose_max ? &d->max_pts : &d->min_pts;
    *order = av_compare_ts(t->ts, t->tb, (int64_t)value, pkt->time_base);
    return true;
}

bool vip_set_bound(uint64_t demux, uint64_t packet, uint64_t value, uint64_t choose_max)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    Timestamp *t = choose_max ? &d->max_pts : &d->min_pts;
    *t = (Timestamp){ .ts = (int64_t)value, .tb = pkt->time_base };
    return true;
}

bool vip_packet_times(uint64_t packet, uint64_t pts, uint64_t dts)
{
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    pkt->pts = (int64_t)pts;
    pkt->dts = (int64_t)dts;
    return true;
}

bool vip_discontinuity(uint64_t demux, uint64_t stream, uint64_t packet)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    ts_discontinuity_process(d, &ds->ist, pkt);
    return true;
}

bool vip_predict(uint64_t stream, uint64_t packet, uint64_t frame, uint64_t *code)
{
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    *code = ist_dts_update(ds, pkt, (FrameData *)(uintptr_t)frame);
    return true;
}
