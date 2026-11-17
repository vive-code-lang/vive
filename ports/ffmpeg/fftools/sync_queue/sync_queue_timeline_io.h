/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked filter graph. */

bool vsq_stream_count(uint64_t sq, uint64_t *n)
{
    *n = ((SyncQueue *)(uintptr_t)sq)->nb_streams;
    return true;
}

bool vsq_state(uint64_t sq, uint64_t i, uint64_t *pts, uint64_t *tb, uint64_t *limiting, uint64_t *finished)
{
    SyncQueueStream *s = &((SyncQueue *)(uintptr_t)sq)->streams[i];
    *pts = s->head_ts;
    *tb = (uintptr_t)&s->tb;
    *limiting = s->limiting;
    *finished = s->finished;
    return true;
}

bool vsq_queue_state(uint64_t sq, uint64_t *head, uint64_t *ended)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    *head = q->head_stream;
    *ended = q->head_finished_stream;
    return true;
}

bool vsq_compare(uint64_t a, uint64_t ta, uint64_t b, uint64_t tb, uint64_t *order)
{
    *order = av_compare_ts((int64_t)a, *(AVRational *)(uintptr_t)ta, (int64_t)b, *(AVRational *)(uintptr_t)tb);
    return true;
}

bool vsq_rescale(uint64_t value, uint64_t from, uint64_t to, uint64_t *scaled)
{
    *scaled = av_rescale_q((int64_t)value, *(AVRational *)(uintptr_t)from, *(AVRational *)(uintptr_t)to);
    return true;
}

bool vsq_timebase_us(uint64_t *tb)
{
    static const AVRational micros = {1, AV_TIME_BASE};
    *tb = (uintptr_t)&micros;
    return true;
}

bool vsq_mark_stream(uint64_t sq, uint64_t i, uint64_t secondary)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    SyncQueueStream *s = &q->streams[i];
    if (!s->finished)
        av_log(q->logctx, AV_LOG_DEBUG, secondary ? "sq: finish secondary %u; head ts %s\n" : "sq: finish %u; head ts %s\n",
               (unsigned)i, av_ts2timestr(s->head_ts, &s->tb));
    s->finished = 1;
    return true;
}

bool vsq_mark_queue(uint64_t sq)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    q->finished = 1;
    av_log(q->logctx, AV_LOG_DEBUG, "sq: finish queue\n");
    return true;
}

bool vsq_set_head(uint64_t sq, uint64_t i, uint64_t finished)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    if (finished) q->head_finished_stream = i;
    else          q->head_stream = i;
    return true;
}

bool vsq_set_timestamp(uint64_t sq, uint64_t i, uint64_t value)
{
    ((SyncQueue *)(uintptr_t)sq)->streams[i].head_ts = (int64_t)value;
    return true;
}

bool vsq_assert_limiting(uint64_t sq)
{
    av_assert0(((SyncQueue *)(uintptr_t)sq)->have_limiting);
    return true;
}

bool vsq_seed_head(uint64_t sq, uint64_t first)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    av_assert0(first < UINT_MAX);
    q->head_stream = first;
    return true;
}

bool vsq_size_limit(uint64_t sq, uint64_t *duration)
{
    *duration = ((SyncQueue *)(uintptr_t)sq)->buf_size_us;
    return true;
}

bool vsq_peek(uint64_t sq, uint64_t i, uint64_t index, uint64_t *ok, uint64_t *item)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    void *entry = NULL;
    *ok = av_container_fifo_peek(q->streams[i].fifo, &entry, index) >= 0;
    *item = (uintptr_t)entry;
    return true;
}

bool vsq_end_timestamp(uint64_t sq, uint64_t item, uint64_t count, uint64_t *end)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    SyncQueueFrame f = q->type == SYNC_QUEUE_FRAMES ? SQFRAME((AVFrame *)(uintptr_t)item) : SQPKT((AVPacket *)(uintptr_t)item);
    *end = frame_end(q, f, count);
    return true;
}

bool vsq_heartbeat_log(uint64_t sq, uint64_t i, uint64_t ts)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    SyncQueueStream *s = &q->streams[i];
    av_log(q->logctx, AV_LOG_DEBUG, "sq: %u overflow heardbeat %s -> %s\n", (unsigned)i,
           av_ts2timestr(s->head_ts, &s->tb), av_ts2timestr((int64_t)ts, &s->tb));
    return true;
}
