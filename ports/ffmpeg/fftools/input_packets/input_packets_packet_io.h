/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked input setup. */

bool vip_warning_index(uint64_t demux, uint64_t packet, uint64_t *index, uint64_t *warned)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    *index = pkt->stream_index;
    *warned = d->nb_streams_warn;
    return true;
}

bool vip_new_stream(uint64_t demux, uint64_t packet, uint64_t next)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    const AVStream *st = d->f.ctx->streams[pkt->stream_index];
    av_log(d, AV_LOG_WARNING, "New %s stream with index %d at pos:%"PRId64" and DTS:%ss\n",
           av_get_media_type_string(st->codecpar->codec_type), pkt->stream_index, pkt->pos, av_ts2timestr(pkt->dts,&st->time_base));
    d->nb_streams_warn = (int)next;
    return true;
}

bool vip_packet_data(uint64_t packet, uint64_t *frame)
{
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    *frame = (uintptr_t)packet_data(pkt);
    return true;
}

bool vip_fix_timestamps(uint64_t demux, uint64_t packet, uint64_t frame, uint64_t *code)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    *code = ts_fixup(d, pkt, (FrameData *)(uintptr_t)frame);
    return true;
}

bool vip_packet_limits(uint64_t demux, uint64_t packet, uint64_t *recording, uint64_t *copy, uint64_t *zero, uint64_t *start, uint64_t *effective, uint64_t *dts)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    *recording = d->recording_time;
    *copy = copy_ts;
    *zero = start_at_zero;
    *start = d->f.start_time;
    *effective = d->f.start_time_effective;
    *dts = ds_from_ist(d->f.streams[pkt->stream_index])->dts;
    return true;
}

bool vip_copy_eof(uint64_t flags, uint64_t bit)
{
    *(unsigned *)(uintptr_t)flags |= (unsigned)bit;
    return true;
}

bool vip_packet_counters(uint64_t demux, uint64_t packet, uint64_t *stream, uint64_t *bytes, uint64_t *packets, uint64_t *size)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    DemuxStream *ds = ds_from_ist(d->f.streams[pkt->stream_index]);
    *stream = (uintptr_t)ds;
    *bytes = ds->data_size;
    *packets = ds->nb_packets;
    *size = pkt->size;
    return true;
}

bool vip_publish_packet(uint64_t stream, uint64_t bytes, uint64_t packets, uint64_t frame)
{
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    ds->data_size = bytes;
    ds->nb_packets = packets;
    ((FrameData *)(uintptr_t)frame)->wallclock[LATENCY_PROBE_DEMUX] = av_gettime_relative();
    return true;
}

bool vip_debug_enabled(uint64_t *enabled)
{
    *enabled = debug_ts;
    return true;
}

bool vip_log_packet(uint64_t demux, uint64_t packet)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    InputFile *f = &d->f;
    InputStream *ist = f->streams[pkt->stream_index];
    av_log(ist, AV_LOG_INFO, "demuxer+ffmpeg -> ist_index:%d:%d type:%s pkt_pts:%s pkt_pts_time:%s pkt_dts:%s pkt_dts_time:%s duration:%s duration_time:%s off:%s off_time:%s\n",
           f->index, pkt->stream_index, av_get_media_type_string(ist->par->codec_type),
           av_ts2str(pkt->pts), av_ts2timestr(pkt->pts, &pkt->time_base),
           av_ts2str(pkt->dts), av_ts2timestr(pkt->dts, &pkt->time_base),
           av_ts2str(pkt->duration), av_ts2timestr(pkt->duration, &pkt->time_base),
           av_ts2str(f->ts_offset), av_ts2timestr(f->ts_offset, &AV_TIME_BASE_Q));
    return true;
}

bool vip_dispatch_packet(uint64_t demux, uint64_t stream, uint64_t packet, uint64_t flags, uint64_t *code)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    pkt->stream_index = ds->sch_idx_stream;
    *code = sch_demux_send(d->sch, d->f.index, pkt, (unsigned)flags);
    return true;
}

bool vip_finish_stream(uint64_t demux, uint64_t stream, uint64_t packet, uint64_t *finished, uint64_t *used)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    DemuxStream *ds = (DemuxStream *)(uintptr_t)stream;
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    av_packet_unref(pkt);
    av_log(ds, AV_LOG_VERBOSE, "All consumers of this stream are done\n");
    ds->finished = 1;
    *finished = ++d->nb_streams_finished;
    *used = d->nb_streams_used;
    return true;
}

bool vip_all_finished(uint64_t demux)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    av_log(d, AV_LOG_VERBOSE, "All consumers are done\n");
    return true;
}

bool vip_send_error(uint64_t demux, uint64_t description, uint64_t code)
{
    Demuxer *d = (Demuxer *)(uintptr_t)demux;
    av_log(d, AV_LOG_ERROR, "Unable to send %s packet to consumers: %s\n",
           (const char *)(uintptr_t)description, av_err2str((int)code));
    return true;
}

bool vip_program_count(uint64_t file, uint64_t *n)
{
    InputFile *f = (InputFile *)(uintptr_t)file;
    *n = f->ctx->nb_programs;
    return true;
}

bool vip_program(uint64_t file, uint64_t index, uint64_t *program, uint64_t *streams)
{
    InputFile *f = (InputFile *)(uintptr_t)file;
    AVProgram *p = f->ctx->programs[index];
    *program = (uintptr_t)p;
    *streams = p->nb_stream_indexes;
    return true;
}

bool vip_program_discarded(uint64_t file, uint64_t program, uint64_t index, uint64_t *value)
{
    InputFile *f = (InputFile *)(uintptr_t)file;
    AVProgram *p = (AVProgram *)(uintptr_t)program;
    *value = ds_from_ist(f->streams[p->stream_index[index]])->discard;
    return true;
}

bool vip_discard_program(uint64_t program, uint64_t disposition)
{
    ((AVProgram *)(uintptr_t)program)->discard = (enum AVDiscard)disposition;
    return true;
}

bool vip_clear_thread(uint64_t thread)
{
    DemuxThreadContext *dt = (DemuxThreadContext *)(uintptr_t)thread;
    memset(dt, 0, sizeof(*dt));
    return true;
}

bool vip_thread_allocate_packet(uint64_t thread, uint64_t slot, uint64_t *allocated)
{
    DemuxThreadContext *dt = (DemuxThreadContext *)(uintptr_t)thread;
    AVPacket **p = slot ? &dt->pkt_bsf : &dt->pkt_demux;
    *p = av_packet_alloc();
    *allocated = !!*p;
    return true;
}

bool vip_thread_free_packet(uint64_t thread, uint64_t slot)
{
    DemuxThreadContext *dt = (DemuxThreadContext *)(uintptr_t)thread;
    av_packet_free(slot ? &dt->pkt_bsf : &dt->pkt_demux);
    return true;
}
