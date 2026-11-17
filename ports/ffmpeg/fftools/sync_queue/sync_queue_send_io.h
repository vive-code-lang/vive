/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked filter graph. */

bool vsq_item_clock(uint64_t sq, uint64_t item, uint64_t *stamp, uint64_t *duration)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    if (q->type == SYNC_QUEUE_PACKETS) {
        AVPacket *p = (AVPacket *)(uintptr_t)item;
        *stamp = p->pts; *duration = p->duration;
    } else {
        AVFrame *f = (AVFrame *)(uintptr_t)item;
        *stamp = f->pts; *duration = f->duration;
    }
    return true;
}

bool vsq_sample_clock(uint64_t item, uint64_t samples, uint64_t *stamp, uint64_t *duration)
{
    AVFrame *f = (AVFrame *)(uintptr_t)item;
    *stamp = f->pts;
    *duration = av_rescale_q((int)samples, (AVRational){1, f->sample_rate}, f->time_base);
    return true;
}

bool vsq_stream_clock(uint64_t stream, uint64_t *ts, uint64_t *tb)
{
    SyncQueueStream *s = (SyncQueueStream *)(uintptr_t)stream;
    *ts = s->head_ts; *tb = (uintptr_t)&s->tb;
    return true;
}

bool vsq_same_base(uint64_t a, uint64_t b, uint64_t *equal)
{
    const AVRational *x = (AVRational *)(uintptr_t)a, *y = (AVRational *)(uintptr_t)b;
    *equal = x->num == y->num && x->den == y->den;
    return true;
}

bool vsq_changing_clock(uint64_t stream)
{
    av_assert0(!av_container_fifo_can_read(((SyncQueueStream *)(uintptr_t)stream)->fifo));
    return true;
}

bool vsq_new_clock(uint64_t stream, uint64_t tb)
{
    ((SyncQueueStream *)(uintptr_t)stream)->tb = *(AVRational *)(uintptr_t)tb;
    return true;
}

bool vsq_set_stamp(uint64_t stream, uint64_t ts)
{
    ((SyncQueueStream *)(uintptr_t)stream)->head_ts = (int64_t)ts;
    return true;
}

bool vsq_stream_at(uint64_t sq, uint64_t index, uint64_t *stream)
{
    *stream = (uintptr_t)&((SyncQueue *)(uintptr_t)sq)->streams[index];
    return true;
}

bool vsq_ended(uint64_t stream, uint64_t *yes)
{
    *yes = ((SyncQueueStream *)(uintptr_t)stream)->finished;
    return true;
}

bool vsq_eof_log(uint64_t sq, uint64_t index)
{
    av_log(((SyncQueue *)(uintptr_t)sq)->logctx, AV_LOG_DEBUG, "sq: %u EOF\n", (unsigned)index);
    return true;
}

bool vsq_finish_stream(uint64_t sq, uint64_t index)
{
    finish_stream((SyncQueue *)(uintptr_t)sq, index);
    return true;
}

bool vsq_update_base(uint64_t sq, uint64_t st, uint64_t item)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    SyncQueueFrame f = q->type == SYNC_QUEUE_FRAMES ? SQFRAME((AVFrame *)(uintptr_t)item) : SQPKT((AVPacket *)(uintptr_t)item);
    tb_update(q, (SyncQueueStream *)(uintptr_t)st, f);
    return true;
}

bool vsq_sample_count(uint64_t sq, uint64_t item, uint64_t *n)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    SyncQueueFrame f = q->type == SYNC_QUEUE_FRAMES ? SQFRAME((AVFrame *)(uintptr_t)item) : SQPKT((AVPacket *)(uintptr_t)item);
    *n = frame_samples(q, f);
    return true;
}

bool vsq_set_sample_ticks(uint64_t item, uint64_t n)
{
    AVFrame *f = (AVFrame *)(uintptr_t)item;
    av_assert0(f->sample_rate > 0);
    f->duration = av_rescale_q(n, (AVRational){1, f->sample_rate}, f->time_base);
    return true;
}

bool vsq_send_log(uint64_t sq, uint64_t i, uint64_t ts)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    av_log(q->logctx, AV_LOG_DEBUG, "sq: send %u ts %s\n", (unsigned)i, av_ts2timestr((int64_t)ts, &q->streams[i].tb));
    return true;
}

bool vsq_enqueue(uint64_t st, uint64_t item, uint64_t *code)
{
    *code = av_container_fifo_write(((SyncQueueStream *)(uintptr_t)st)->fifo, (void *)(uintptr_t)item, 0);
    return true;
}

bool vsq_update(uint64_t sq, uint64_t index, uint64_t ts)
{
    stream_update_ts((SyncQueue *)(uintptr_t)sq, index, (int64_t)ts);
    return true;
}

bool vsq_sent_samples(uint64_t st, uint64_t n, uint64_t *samples, uint64_t *frames, uint64_t *fixed, uint64_t *maximum)
{
    SyncQueueStream *s = (SyncQueueStream *)(uintptr_t)st;
    s->samples_queued += n;
    s->samples_sent += n;
    *samples = s->samples_sent; *frames = s->frames_sent; *fixed = s->frame_samples; *maximum = s->frames_max;
    return true;
}

bool vsq_sent_frames(uint64_t st, uint64_t count)
{
    ((SyncQueueStream *)(uintptr_t)st)->frames_sent = count;
    return true;
}

bool vsq_limit_log(uint64_t sq, uint64_t i, uint64_t max)
{
    av_log(((SyncQueue *)(uintptr_t)sq)->logctx, AV_LOG_DEBUG, "sq: %u frames_max %"PRIu64" reached\n", (unsigned)i, max);
    return true;
}

bool vsq_new_queue(uint64_t *q)
{
    *q = (uintptr_t)av_mallocz(sizeof(SyncQueue));
    return true;
}

bool vsq_init_queue(uint64_t sq, uint64_t type, uint64_t us, uint64_t logctx)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    q->type = type; q->buf_size_us = (int64_t)us; q->logctx = (void *)(uintptr_t)logctx;
    q->head_stream = q->head_finished_stream = -1;
    return true;
}

bool vsq_append_stream(uint64_t sq, uint64_t *st, uint64_t *index)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    SyncQueueStream *tmp = av_realloc_array(q->streams, q->nb_streams + 1, sizeof(*q->streams));
    *index = q->nb_streams;
    *st = 0;
    if (tmp) {
        q->streams = tmp;
        memset(&q->streams[*index], 0, sizeof(*q->streams));
        *st = (uintptr_t)&q->streams[*index];
    }
    return true;
}

bool vsq_fifo_alloc(uint64_t sq, uint64_t st, uint64_t *ok)
{
    SyncQueueStream *s = (SyncQueueStream *)(uintptr_t)st;
    s->fifo = ((SyncQueue *)(uintptr_t)sq)->type == SYNC_QUEUE_FRAMES ? av_container_fifo_alloc_avframe(0) : av_container_fifo_alloc_avpacket(0);
    *ok = !!s->fifo;
    return true;
}

bool vsq_publish_stream(uint64_t sq, uint64_t st, uint64_t limiting)
{
    SyncQueue *q = (SyncQueue *)(uintptr_t)sq;
    SyncQueueStream *s = (SyncQueueStream *)(uintptr_t)st;
    s->tb = (AVRational){1, 1};
    s->head_ts = AV_NOPTS_VALUE;
    s->frames_max = UINT64_MAX;
    s->limiting = (int)limiting;
    q->have_limiting |= (int)limiting;
    q->nb_streams++;
    return true;
}

bool vsq_set_max(uint64_t st, uint64_t max, uint64_t *sent)
{
    SyncQueueStream *s = (SyncQueueStream *)(uintptr_t)st;
    s->frames_max = max;
    *sent = s->frames_sent;
    return true;
}

bool vsq_cpu_align(uint64_t *alignment)
{
    *alignment = av_cpu_max_align();
    return true;
}

bool vsq_audio_size(uint64_t sq, uint64_t st, uint64_t size, uint64_t mask)
{
    ((SyncQueueStream *)(uintptr_t)st)->frame_samples = (int)size;
    ((SyncQueue *)(uintptr_t)sq)->align_mask = mask;
    return true;
}

bool vsq_fifo_free(uint64_t sq, uint64_t i)
{
    av_container_fifo_free(&((SyncQueue *)(uintptr_t)sq)->streams[i].fifo);
    return true;
}

bool vsq_free_queue(uint64_t sq, uint64_t target)
{
    av_freep(&((SyncQueue *)(uintptr_t)sq)->streams);
    av_freep((SyncQueue **)(uintptr_t)target);
    return true;
}
