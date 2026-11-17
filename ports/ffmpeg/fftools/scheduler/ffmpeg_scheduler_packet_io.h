/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1, copyright 2023 Anton Khirnov. */

bool vsch_is_finished(uint64_t cell, uint64_t *value)
{
    *value = *(uint8_t *)(uintptr_t)cell;
    return true;
}

bool vsch_mark_finished(uint64_t cell)
{
    *(uint8_t *)(uintptr_t)cell = 1;
    return true;
}

bool vsch_packet_unref(uint64_t pkt)
{
    av_packet_unref((AVPacket *)(uintptr_t)pkt);
    return true;
}

bool vsch_mux_send(uint64_t sch, uint64_t idx, uint64_t port, uint64_t pkt, uint64_t *code)
{
    Scheduler *s = vsch_scheduler(sch);
    *code = send_to_mux(s, &s->mux[idx], port, (AVPacket *)(uintptr_t)pkt);
    return true;
}

bool vsch_decoder_send(uint64_t sch, uint64_t idx, uint64_t pkt, uint64_t *code)
{
    *code = tq_send(vsch_scheduler(sch)->dec[idx].queue, 0, (AVPacket *)(uintptr_t)pkt);
    return true;
}

bool vsch_decoder_finish(uint64_t sch, uint64_t idx)
{
    tq_send_finish(vsch_scheduler(sch)->dec[idx].queue, 0);
    return true;
}

bool vsch_encoder_send(uint64_t sch, uint64_t idx, uint64_t frame, uint64_t *code)
{
    Scheduler *s = vsch_scheduler(sch);
    *code = send_to_enc(s, &s->enc[idx], (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vsch_filter_send(uint64_t sch, uint64_t idx, uint64_t port, uint64_t frame, uint64_t *code)
{
    Scheduler *s = vsch_scheduler(sch);
    *code = send_to_filter(s, &s->filters[idx], port, (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vsch_edge_at(uint64_t edges, uint64_t finished, uint64_t i, uint64_t *kind, uint64_t *idx, uint64_t *port, uint64_t *cell)
{
    SchedulerNode *dst = (SchedulerNode *)(uintptr_t)edges + i;
    *kind = dst->type;
    *idx = dst->idx;
    *port = dst->idx_stream;
    *cell = (uintptr_t)((uint8_t *)(uintptr_t)finished + i);
    return true;
}

bool vsch_frame_has_buffer(uint64_t frame, uint64_t *has)
{
    *has = !!((AVFrame *)(uintptr_t)frame)->buf[0];
    return true;
}

bool vsch_frame_ref(uint64_t dst, uint64_t src, uint64_t *code)
{
    *code = av_frame_ref((AVFrame *)(uintptr_t)dst, (AVFrame *)(uintptr_t)src);
    return true;
}

bool vsch_frame_props(uint64_t dst, uint64_t src, uint64_t *code)
{
    *code = av_frame_copy_props((AVFrame *)(uintptr_t)dst, (AVFrame *)(uintptr_t)src);
    return true;
}

bool vsch_packet_ref(uint64_t dst, uint64_t src, uint64_t *code)
{
    *code = av_packet_ref((AVPacket *)(uintptr_t)dst, (AVPacket *)(uintptr_t)src);
    return true;
}

bool vsch_frame_unref(uint64_t frame)
{
    av_frame_unref((AVFrame *)(uintptr_t)frame);
    return true;
}

bool vsch_fifo_space(uint64_t ms, uint64_t *space)
{
    *space = av_fifo_can_write(((SchMuxStream *)(uintptr_t)ms)->pre_mux_queue.fifo);
    return true;
}

bool vsch_fifo_limits(uint64_t ms, uint64_t *packets, uint64_t *bytes, uint64_t *threshold, uint64_t *max)
{
    PreMuxQueue *q = &((SchMuxStream *)(uintptr_t)ms)->pre_mux_queue;
    *packets = av_fifo_can_read(q->fifo);
    *bytes = q->data_size;
    *threshold = q->data_threshold;
    *max = (size_t)q->max_packets;
    return true;
}

bool vsch_data_size(uint64_t pkt, uint64_t *size)
{
    *size = ((AVPacket *)(uintptr_t)pkt)->size;
    return true;
}

bool vsch_grow_fifo(uint64_t ms, uint64_t by, uint64_t *code)
{
    *code = av_fifo_grow2(((SchMuxStream *)(uintptr_t)ms)->pre_mux_queue.fifo, by);
    return true;
}

bool vsch_too_many(uint64_t mux, uint64_t *code)
{
    av_log((SchMux *)(uintptr_t)mux, AV_LOG_ERROR, "Too many packets buffered for output stream.\n");
    *code = AVERROR_BUFFER_TOO_SMALL;
    return true;
}

bool vsch_allocate_packet(uint64_t *pkt)
{
    *pkt = (uintptr_t)av_packet_alloc();
    return true;
}

bool vsch_buffer_move(uint64_t ms, uint64_t dest, uint64_t src)
{
    AVPacket *stored = (AVPacket *)(uintptr_t)dest;
    av_packet_move_ref(stored, (AVPacket *)(uintptr_t)src);
    ((SchMuxStream *)(uintptr_t)ms)->pre_mux_queue.data_size += stored->size;
    return true;
}

bool vsch_buffer_write(uint64_t ms, uint64_t pkt)
{
    AVPacket *stored = (AVPacket *)(uintptr_t)pkt;
    av_fifo_write(((SchMuxStream *)(uintptr_t)ms)->pre_mux_queue.fifo, &stored, 1);
    return true;
}

bool vsch_mux_started(uint64_t mux, uint64_t *started)
{
    *started = atomic_load(&((SchMux *)(uintptr_t)mux)->mux_started);
    return true;
}

bool vsch_mux_lock(uint64_t sch, uint64_t acquire)
{
    pthread_mutex_t *lock = &vsch_scheduler(sch)->mux_ready_lock;
    if (acquire) pthread_mutex_lock(lock);
    else         pthread_mutex_unlock(lock);
    return true;
}

bool vsch_packet_stamp(uint64_t pkt, uint64_t *stamp)
{
    AVPacket *p = (AVPacket *)(uintptr_t)pkt;
    *stamp = p->dts == AV_NOPTS_VALUE ? AV_NOPTS_VALUE :
             av_rescale_q(p->dts + p->duration, p->time_base, AV_TIME_BASE_Q);
    return true;
}

bool vsch_mux_eof(uint64_t ms, uint64_t *closed)
{
    *closed = ((SchMuxStream *)(uintptr_t)ms)->init_eof;
    return true;
}

bool vsch_send_mux_queue(uint64_t mux, uint64_t port, uint64_t pkt, uint64_t *code)
{
    *code = tq_send(((SchMux *)(uintptr_t)mux)->queue, port, (AVPacket *)(uintptr_t)pkt);
    return true;
}

bool vsch_finish_mux_queue(uint64_t mux, uint64_t port)
{
    tq_send_finish(((SchMux *)(uintptr_t)mux)->queue, port);
    return true;
}

bool vsch_update_stream(uint64_t sch, uint64_t ms, uint64_t pkt, uint64_t stamp)
{
    Scheduler *s = vsch_scheduler(sch);
    SchMuxStream *stream = (SchMuxStream *)(uintptr_t)ms;
    pthread_mutex_lock(&s->schedule_lock);
    if (pkt) stream->last_dts = (int64_t)stamp;
    else     stream->source_finished = 1;
    schedule_update_locked(s);
    pthread_mutex_unlock(&s->schedule_lock);
    return true;
}
