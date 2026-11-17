/* SPDX-License-Identifier: LGPL-2.1-or-later */
static AVFilterContext *vm_ctx(uint64_t host) { return (AVFilterContext *)(uintptr_t)host; }
static MovieContext *vm_movie(uint64_t host) { return vm_ctx(host)->priv; }
static MovieStream *vm_stream(uint64_t host, uint64_t i) { return &vm_movie(host)->st[i]; }

bool vm_wanted(uint64_t h, uint64_t i, uint64_t *r) { *r = ff_outlink_frame_wanted(vm_ctx(h)->outputs[i]); return true; }
bool vm_has_packet(uint64_t h, uint64_t *r) { *r = !!vm_movie(h)->pkt->buf; return true; }
bool vm_read(uint64_t h, uint64_t *r) { MovieContext *m = vm_movie(h); *r = av_read_frame(m->format_ctx, m->pkt); return true; }
bool vm_packet_index(uint64_t h, uint64_t *i, uint64_t *largest)
{
    MovieContext *m = vm_movie(h);
    *i = m->pkt->stream_index; *largest = m->max_stream_index;
    return true;
}
bool vm_packet_output(uint64_t h, uint64_t i, uint64_t *out) { *out = vm_movie(h)->out_index[i]; return true; }
bool vm_unref(uint64_t h) { av_packet_unref(vm_movie(h)->pkt); return true; }
bool vm_receive(uint64_t h, uint64_t i, uint64_t *r)
{
    MovieStream *s = vm_stream(h, i);
    *r = avcodec_receive_frame(s->codec_ctx, s->frame);
    return true;
}
bool vm_submit(uint64_t h, uint64_t i, uint64_t drain, uint64_t *r)
{
    *r = avcodec_send_packet(vm_stream(h, i)->codec_ctx, drain ? NULL : vm_movie(h)->pkt);
    return true;
}
bool vm_timing(uint64_t h, uint64_t i, uint64_t *pts, uint64_t *previous,
               uint64_t *offset, uint64_t *threshold, uint64_t *num, uint64_t *den)
{
    MovieStream *s = vm_stream(h, i);
    AVRational tb = vm_ctx(h)->outputs[i]->time_base;
    *pts = s->frame->best_effort_timestamp;
    *previous = s->last_pts;
    *offset = vm_movie(h)->ts_offset;
    *threshold = s->discontinuity_threshold;
    *num = tb.num;
    *den = tb.den;
    return true;
}
bool vm_remember_pts(uint64_t h, uint64_t i, uint64_t pts) { vm_stream(h, i)->last_pts = (int64_t)pts; return true; }
bool vm_discontinuity(uint64_t h, uint64_t i, uint64_t diff, uint64_t offset)
{
    av_log(vm_ctx(h), AV_LOG_VERBOSE, "Discontinuity in stream:%d diff:%"PRId64"\n", (int)i, (int64_t)diff);
    vm_movie(h)->ts_offset = (int64_t)offset;
    return true;
}
bool vm_emit(uint64_t h, uint64_t i, uint64_t pts, uint64_t *r)
{
    MovieStream *s = vm_stream(h, i);
    AVFrame *frame;
    s->frame->pts = (int64_t)pts;
    frame = av_frame_clone(s->frame);
    *r = frame ? ff_filter_frame(vm_ctx(h)->outputs[i], frame) : AVERROR(ENOMEM);
    return true;
}
bool vm_ready(uint64_t h) { ff_filter_set_ready(vm_ctx(h), 100); return true; }
bool vm_drained(uint64_t h, uint64_t i, uint64_t *yes) { *yes = vm_stream(h, i)->eof; return true; }
bool vm_mark_drained(uint64_t h, uint64_t i, uint64_t yes) { vm_stream(h, i)->eof = yes; return true; }
bool vm_file_eof(uint64_t h, uint64_t yes) { vm_movie(h)->eof = yes; return true; }
bool vm_end_stream(uint64_t h, uint64_t i)
{
    ff_outlink_set_status(vm_ctx(h)->outputs[i], AVERROR_EOF, vm_stream(h, i)->last_pts);
    return true;
}
bool vm_loop_state(uint64_t h, uint64_t *count, uint64_t *origin, uint64_t *start)
{
    MovieContext *m = vm_movie(h);
    *count = m->loop_count; *origin = m->seek_point; *start = m->format_ctx->start_time;
    return true;
}
bool vm_loop_count(uint64_t h, uint64_t count) { vm_movie(h)->loop_count = count; return true; }
bool vm_log_rewind(uint64_t h, uint64_t status)
{
    if (status) av_log(vm_ctx(h), AV_LOG_ERROR, "Unable to loop: %s\n", av_err2str((int)status));
    else av_log(vm_ctx(h), AV_LOG_VERBOSE, "Stream finished, looping.\n");
    return true;
}
bool vm_seek(uint64_t h, uint64_t stream, uint64_t stamp, uint64_t flags, uint64_t *r)
{
    *r = av_seek_frame(vm_movie(h)->format_ctx, (int)stream, (int64_t)stamp, (int)flags);
    return true;
}
bool vm_flush(uint64_t h, uint64_t i) { avcodec_flush_buffers(vm_stream(h, i)->codec_ctx); return true; }

static int activate(AVFilterContext *ctx)
{
    const MovieContext *m = ctx->priv;
    uint64_t r;
    return vive_movie_activate((uintptr_t)ctx, ctx->nb_outputs, m->eof, AVERROR(EAGAIN),
                               AVERROR_EOF, FFERROR_NOT_READY, AVSEEK_FLAG_BACKWARD, &r)
           ? (int)(int64_t)r : AVERROR_BUG;
}
