/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1, copyright 2023 Anton Khirnov. */

bool vsch_open_callback(uint64_t enc, uint64_t *callback)
{
    *callback = !!((SchEnc *)(uintptr_t)enc)->open_cb;
    return true;
}

bool vsch_is_opened(uint64_t enc, uint64_t *opened)
{
    *opened = ((SchEnc *)(uintptr_t)enc)->opened;
    return true;
}

bool vsch_uses_sync(uint64_t enc, uint64_t *enabled)
{
    *enabled = ((SchEnc *)(uintptr_t)enc)->sq_idx[0] >= 0;
    return true;
}

bool vsch_open_encoder(uint64_t enc, uint64_t frame, uint64_t *code)
{
    SchEnc *e = (SchEnc *)(uintptr_t)enc;
    *code = e->open_cb(e->task.func_arg, (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vsch_set_samples(uint64_t sch, uint64_t enc, uint64_t size)
{
    SchEnc *e = (SchEnc *)(uintptr_t)enc;
    SchSyncQueue *sq;
    av_assert0(e->sq_idx[0] >= 0);
    sq = &vsch_scheduler(sch)->sq_enc[e->sq_idx[0]];
    pthread_mutex_lock(&sq->lock);
    sq_frame_samples(sq->sq, e->sq_idx[1], size);
    pthread_mutex_unlock(&sq->lock);
    return true;
}

bool vsch_encoder_opened(uint64_t enc)
{
    ((SchEnc *)(uintptr_t)enc)->opened = 1;
    return true;
}

bool vsch_enc_queue_state(uint64_t enc, uint64_t *finished)
{
    *finished = ((SchEnc *)(uintptr_t)enc)->in_finished;
    return true;
}

bool vsch_enc_finish_input(uint64_t enc)
{
    tq_send_finish(((SchEnc *)(uintptr_t)enc)->queue, 0);
    return true;
}

bool vsch_enc_send_frame(uint64_t enc, uint64_t frame, uint64_t *code)
{
    *code = tq_send(((SchEnc *)(uintptr_t)enc)->queue, 0, (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vsch_enc_queue_error(uint64_t enc)
{
    ((SchEnc *)(uintptr_t)enc)->in_finished = 1;
    return true;
}

bool vsch_sync_send(uint64_t sq, uint64_t enc, uint64_t frame, uint64_t *code)
{
    SchSyncQueue *q = (SchSyncQueue *)(uintptr_t)sq;
    SchEnc *e = (SchEnc *)(uintptr_t)enc;
    *code = sq_send(q->sq, e->sq_idx[1], SQFRAME((AVFrame *)(uintptr_t)frame));
    return true;
}

bool vsch_sync_receive(uint64_t sq, uint64_t *index, uint64_t *frame)
{
    SchSyncQueue *q = (SchSyncQueue *)(uintptr_t)sq;
    *index = sq_receive(q->sq, -1, SQFRAME(q->frame));
    *frame = (uintptr_t)q->frame;
    return true;
}

bool vsch_sync_encoder(uint64_t sch, uint64_t sq, uint64_t index, uint64_t *enc)
{
    SchSyncQueue *q = (SchSyncQueue *)(uintptr_t)sq;
    *enc = (uintptr_t)&vsch_scheduler(sch)->enc[q->enc_idx[index]];
    return true;
}

bool vsch_sync_count(uint64_t sq, uint64_t *count)
{
    *count = ((SchSyncQueue *)(uintptr_t)sq)->nb_enc_idx;
    return true;
}

bool vsch_sync_mutex(uint64_t sq, uint64_t acquire)
{
    pthread_mutex_t *lock = &((SchSyncQueue *)(uintptr_t)sq)->lock;
    if (acquire) pthread_mutex_lock(lock);
    else         pthread_mutex_unlock(lock);
    return true;
}

bool vsch_enc_destinations(uint64_t enc, uint64_t *size)
{
    *size = ((SchEnc *)(uintptr_t)enc)->nb_dst;
    return true;
}

bool vsch_enc_destination(uint64_t enc, uint64_t i, uint64_t *kind, uint64_t *idx, uint64_t *port)
{
    SchedulerNode node = ((SchEnc *)(uintptr_t)enc)->dst[i];
    *kind = node.type;
    *idx = node.idx;
    *port = node.idx_stream;
    return true;
}

bool vsch_finish_source(uint64_t sch, uint64_t idx, uint64_t port)
{
    Scheduler *s = vsch_scheduler(sch);
    pthread_mutex_lock(&s->schedule_lock);
    s->mux[idx].streams[port].source_finished = 1;
    schedule_update_locked(s);
    pthread_mutex_unlock(&s->schedule_lock);
    return true;
}

bool vsch_get_sync(uint64_t sch, uint64_t enc, uint64_t *sq)
{
    SchEnc *e = (SchEnc *)(uintptr_t)enc;
    *sq = (uintptr_t)&vsch_scheduler(sch)->sq_enc[e->sq_idx[0]];
    return true;
}
