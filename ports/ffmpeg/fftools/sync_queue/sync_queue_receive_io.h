/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked filter graph. */

bool vsq_rx_layout(uint64_t frame, uint64_t *planar, uint64_t *channels, uint64_t *bytes, uint64_t *fixed)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *planar = av_sample_fmt_is_planar(f->format);
    *channels = f->ch_layout.nb_channels;
    *bytes = av_get_bytes_per_sample(f->format);
    *fixed = FF_ARRAY_ELEMS(f->data);
    return true;
}

bool vsq_rx_count(uint64_t frame, uint64_t *n)
{
    *n = ((AVFrame *)(uintptr_t)frame)->nb_samples;
    return true;
}

bool vsq_rx_offset_plane(uint64_t frame, uint64_t i, uint64_t offset, uint64_t mirror)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    f->extended_data[i] += (int)offset;
    if (mirror) f->data[i] = f->extended_data[i];
    return true;
}

bool vsq_rx_offset_shape(uint64_t frame, uint64_t n, uint64_t offset)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    f->linesize[0] -= (int)offset;
    f->nb_samples -= (int)n;
    f->duration = av_rescale_q(f->nb_samples, (AVRational){1, f->sample_rate}, f->time_base);
    f->pts += av_rescale_q(n, (AVRational){1, f->sample_rate}, f->time_base);
    return true;
}

bool vsq_rx_alignment(uint64_t sq, uint64_t frame, uint64_t *address, uint64_t *line, uint64_t *mask)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *address = (uintptr_t)f->data[0]; *line = f->linesize[0]; *mask = ((SyncQueue *)(uintptr_t)sq)->align_mask;
    return true;
}

bool vsq_rx_peek(uint64_t st, uint64_t *item)
{
    void *p = NULL;
    int ret = av_container_fifo_peek(((SyncQueueStream *)(uintptr_t)st)->fifo, &p, 0);
    av_assert0(ret >= 0);
    *item = (uintptr_t)p;
    return true;
}

bool vsq_rx_aligned(uint64_t sq, uint64_t frame, uint64_t *yes)
{
    *yes = frame_is_aligned((SyncQueue *)(uintptr_t)sq, (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vsq_rx_ref(uint64_t dst, uint64_t src, uint64_t *code)
{
    *code = av_frame_ref((AVFrame *)(uintptr_t)dst, (AVFrame *)(uintptr_t)src);
    return true;
}

bool vsq_rx_set_count(uint64_t frame, uint64_t n)
{
    ((AVFrame *)(uintptr_t)frame)->nb_samples = n;
    return true;
}

bool vsq_rx_offset(uint64_t frame, uint64_t n)
{
    offset_audio((AVFrame *)(uintptr_t)frame, n);
    return true;
}

bool vsq_rx_subtract(uint64_t st, uint64_t n)
{
    ((SyncQueueStream *)(uintptr_t)st)->samples_queued -= n;
    return true;
}

bool vsq_rx_copy_layout(uint64_t dst, uint64_t src, uint64_t *code)
{
    *code = av_channel_layout_copy(&((AVFrame *)(uintptr_t)dst)->ch_layout, &((AVFrame *)(uintptr_t)src)->ch_layout);
    return true;
}

bool vsq_rx_prepare(uint64_t dst, uint64_t src, uint64_t n)
{
    AVFrame *d = (AVFrame *)(uintptr_t)dst;
    d->format = ((AVFrame *)(uintptr_t)src)->format;
    d->nb_samples = n;
    return true;
}

bool vsq_rx_buffer(uint64_t dst, uint64_t *code)
{
    *code = av_frame_get_buffer((AVFrame *)(uintptr_t)dst, 0);
    return true;
}

bool vsq_rx_properties(uint64_t dst, uint64_t src, uint64_t *code)
{
    *code = av_frame_copy_props((AVFrame *)(uintptr_t)dst, (AVFrame *)(uintptr_t)src);
    return true;
}

bool vsq_rx_copy_samples(uint64_t dst, uint64_t src, uint64_t i, uint64_t n)
{
    AVFrame *d = (AVFrame *)(uintptr_t)dst, *s = (AVFrame *)(uintptr_t)src;
    av_samples_copy(d->extended_data, s->extended_data, i, 0, n, d->ch_layout.nb_channels, d->format);
    return true;
}

bool vsq_rx_drain(uint64_t st)
{
    av_container_fifo_drain(((SyncQueueStream *)(uintptr_t)st)->fifo, 1);
    return true;
}

bool vsq_rx_duration(uint64_t frame, uint64_t n)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    f->duration = av_rescale_q(n, (AVRational){1, f->sample_rate}, f->time_base);
    return true;
}

bool vsq_rx_unref(uint64_t frame)
{
    av_frame_unref((AVFrame *)(uintptr_t)frame);
    return true;
}

bool vsq_rx_readable(uint64_t st, uint64_t *n)
{
    *n = av_container_fifo_can_read(((SyncQueueStream *)(uintptr_t)st)->fifo);
    return true;
}

bool vsq_rx_request(uint64_t st, uint64_t *fixed, uint64_t *queued, uint64_t *finished)
{
    SyncQueueStream *s = (SyncQueueStream *)(uintptr_t)st;
    *fixed = s->frame_samples; *queued = s->samples_queued; *finished = s->finished;
    return true;
}

bool vsq_rx_queue_limits(uint64_t sq, uint64_t *head, uint64_t *limiting, uint64_t *finished)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    *head = q->head_stream; *limiting = q->have_limiting; *finished = q->finished;
    return true;
}

bool vsq_rx_compare_head(uint64_t sq, uint64_t idx, uint64_t ts, uint64_t head, uint64_t *order)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    *order = av_compare_ts((int64_t)ts, q->streams[idx].tb, q->streams[head].head_ts, q->streams[head].tb);
    return true;
}

bool vsq_rx_read_samples(uint64_t sq, uint64_t st, uint64_t dst, uint64_t n, uint64_t *code)
{
    *code = receive_samples((SyncQueue *)(uintptr_t)sq, (SyncQueueStream *)(uintptr_t)st, (AVFrame *)(uintptr_t)dst, n);
    return true;
}

bool vsq_rx_read_whole(uint64_t sq, uint64_t st, uint64_t dst)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    SyncQueueStream *s = (SyncQueueStream *)(uintptr_t)st;
    SyncQueueFrame f = q->type == SYNC_QUEUE_FRAMES ? SQFRAME((AVFrame *)(uintptr_t)dst) : SQPKT((AVPacket *)(uintptr_t)dst);
    int ret = av_container_fifo_read(s->fifo, (void *)(uintptr_t)dst, 0);
    av_assert0(ret >= 0);
    int samples = frame_samples(q, f);
    av_assert0(s->samples_queued >= samples);
    s->samples_queued -= samples;
    return true;
}

bool vsq_rx_received(uint64_t sq, uint64_t idx, uint64_t dst, uint64_t head)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    SyncQueueFrame f = q->type == SYNC_QUEUE_FRAMES ? SQFRAME((AVFrame *)(uintptr_t)dst) : SQPKT((AVPacket *)(uintptr_t)dst);
    SyncQueueStream *s = &q->streams[idx], *h = (int)head >= 0 ? &q->streams[head] : NULL;
    av_log(q->logctx, AV_LOG_DEBUG, "sq: receive %u ts %s queue head %d ts %s\n", (unsigned)idx,
           av_ts2timestr(frame_end(q, f, 0), &s->tb), q->head_stream, h ? av_ts2timestr(h->head_ts, &h->tb) : "N/A");
    return true;
}

bool vsq_rx_receive_one(uint64_t sq, uint64_t index, uint64_t dst, uint64_t *code)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    SyncQueueFrame f = q->type == SYNC_QUEUE_FRAMES ? SQFRAME((AVFrame *)(uintptr_t)dst) : SQPKT((AVPacket *)(uintptr_t)dst);
    *code = receive_for_stream(q, index, f);
    return true;
}

bool vsq_rx_receive_any(uint64_t sq, uint64_t index, uint64_t dst, uint64_t *code)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    SyncQueueFrame f = q->type == SYNC_QUEUE_FRAMES ? SQFRAME((AVFrame *)(uintptr_t)dst) : SQPKT((AVPacket *)(uintptr_t)dst);
    *code = receive_internal(q, (int)index, f);
    return true;
}

bool vsq_rx_heartbeat(uint64_t sq, uint64_t idx, uint64_t *fired)
{
    *fired = overflow_heartbeat((SyncQueue *)(uintptr_t)sq, (int)idx);
    return true;
}
