/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1, copyright 2023 Anton Khirnov. */

bool vsch_choked(uint64_t waiter, uint64_t *value)
{
    *value = atomic_load(&((SchWaiter *)(uintptr_t)waiter)->choked);
    return true;
}

bool vsch_waiter_mutex(uint64_t waiter, uint64_t acquire)
{
    pthread_mutex_t *lock = &((SchWaiter *)(uintptr_t)waiter)->lock;
    if (acquire) pthread_mutex_lock(lock);
    else         pthread_mutex_unlock(lock);
    return true;
}

bool vsch_waiter_sleep(uint64_t waiter)
{
    SchWaiter *w = (SchWaiter *)(uintptr_t)waiter;
    pthread_cond_wait(&w->cond, &w->lock);
    return true;
}

bool vsch_store_choke(uint64_t waiter, uint64_t choked)
{
    atomic_store(&((SchWaiter *)(uintptr_t)waiter)->choked, (int)choked);
    return true;
}

bool vsch_wake_waiter(uint64_t waiter)
{
    pthread_cond_signal(&((SchWaiter *)(uintptr_t)waiter)->cond);
    return true;
}

bool vsch_observe_waiter(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t *code)
{
    Scheduler *s = vsch_scheduler(sch);
    *code = waiter_wait(s, vsch_waiter(s, kind, idx));
    return true;
}

bool vsch_packet_stream(uint64_t pkt, uint64_t *port)
{
    *port = ((AVPacket *)(uintptr_t)pkt)->stream_index;
    return true;
}

bool vsch_flush_demux(uint64_t sch, uint64_t idx, uint64_t pkt, uint64_t *ret)
{
    Scheduler *s = vsch_scheduler(sch);
    *ret = demux_flush(s, &s->demux[idx], (AVPacket *)(uintptr_t)pkt);
    return true;
}

bool vsch_send_stream(uint64_t sch, uint64_t idx, uint64_t port, uint64_t pkt, uint64_t flags, uint64_t *code)
{
    Scheduler *s = vsch_scheduler(sch);
    SchDemux *d = &s->demux[idx];
    av_assert0(port < d->nb_streams);
    *code = demux_send_for_stream(s, d, &d->streams[port], (AVPacket *)(uintptr_t)pkt, flags);
    return true;
}

bool vsch_flush_edge(uint64_t sch, uint64_t idx, uint64_t port, uint64_t j, uint64_t *closed, uint64_t *kind, uint64_t *target)
{
    SchDemuxStream *ds = &vsch_scheduler(sch)->demux[idx].streams[port];
    *closed = ds->dst_finished[j];
    *kind = ds->dst[j].type;
    *target = ds->dst[j].idx;
    return true;
}

bool vsch_has_end_queue(uint64_t sch, uint64_t idx, uint64_t *value)
{
    *value = !!vsch_scheduler(sch)->dec[idx].queue_end_ts;
    return true;
}

bool vsch_receive_stamp(uint64_t sch, uint64_t idx, uint64_t *code, uint64_t *stamp, uint64_t *num, uint64_t *den)
{
    Timestamp ts = {0};
    *code = av_thread_message_queue_recv(vsch_scheduler(sch)->dec[idx].queue_end_ts, &ts, 0);
    *stamp = ts.ts;
    *num = ts.tb.num;
    *den = ts.tb.den;
    return true;
}

bool vsch_later(uint64_t a, uint64_t an, uint64_t ad, uint64_t b, uint64_t bn, uint64_t bd, uint64_t *flag)
{
    *flag = av_compare_ts((int64_t)a, (AVRational){ (int)an, (int)ad },
                          (int64_t)b, (AVRational){ (int)bn, (int)bd }) < 0;
    return true;
}

bool vsch_write_stamp(uint64_t pkt, uint64_t stamp, uint64_t num, uint64_t den)
{
    AVPacket *p = (AVPacket *)(uintptr_t)pkt;
    p->pts = (int64_t)stamp;
    p->time_base = (AVRational){ (int)num, (int)den };
    return true;
}

bool vsch_expect_end(uint64_t dec, uint64_t *enabled)
{
    *enabled = ((SchDec *)(uintptr_t)dec)->expect_end_ts;
    return true;
}

bool vsch_send_end(uint64_t dec, uint64_t pkt, uint64_t *code)
{
    AVPacket *p = (AVPacket *)(uintptr_t)pkt;
    Timestamp ts = { .ts = p->pts, .tb = p->time_base };
    *code = av_thread_message_queue_send(((SchDec *)(uintptr_t)dec)->queue_end_ts, &ts, 0);
    return true;
}

bool vsch_set_expect_end(uint64_t dec, uint64_t flag)
{
    ((SchDec *)(uintptr_t)dec)->expect_end_ts = flag;
    return true;
}

bool vsch_read_decoder(uint64_t dec, uint64_t pkt, uint64_t *code)
{
    int index;
    *code = tq_receive(((SchDec *)(uintptr_t)dec)->queue, &index, (AVPacket *)(uintptr_t)pkt);
    av_assert0(index <= 0);
    return true;
}

bool vsch_packet_fields(uint64_t pkt, uint64_t *data, uint64_t *sides)
{
    AVPacket *p = (AVPacket *)(uintptr_t)pkt;
    *data = (uintptr_t)p->data;
    *sides = p->side_data_elems;
    return true;
}

bool vsch_lock_schedule(uint64_t sch, uint64_t acquire)
{
    pthread_mutex_t *lock = &vsch_scheduler(sch)->schedule_lock;
    if (acquire) pthread_mutex_lock(lock);
    else         pthread_mutex_unlock(lock);
    return true;
}

bool vsch_schedule_locked(uint64_t sch)
{
    schedule_update_locked(vsch_scheduler(sch));
    return true;
}

bool vsch_filter_status(uint64_t fg, uint64_t port, uint64_t direction, uint64_t *done)
{
    SchFilterIn *input = &((SchFilterGraph *)(uintptr_t)fg)->inputs[port];
    *done = direction ? input->receive_finished : input->send_finished;
    return true;
}

bool vsch_mark_filter(uint64_t fg, uint64_t port, uint64_t direction)
{
    SchFilterIn *input = &((SchFilterGraph *)(uintptr_t)fg)->inputs[port];
    if (direction) input->receive_finished = 1;
    else           input->send_finished = 1;
    return true;
}

bool vsch_filter_finish(uint64_t fg, uint64_t port, uint64_t direction)
{
    ThreadQueue *q = ((SchFilterGraph *)(uintptr_t)fg)->queue;
    if (direction) tq_receive_finish(q, port);
    else           tq_send_finish(q, port);
    return true;
}

bool vsch_count_filter_done(uint64_t fg, uint64_t direction, uint64_t *done, uint64_t *total)
{
    SchFilterGraph *f = (SchFilterGraph *)(uintptr_t)fg;
    *done = direction ? ++f->nb_inputs_finished_receive : ++f->nb_inputs_finished_send;
    *total = f->nb_inputs;
    return true;
}

bool vsch_push_filter(uint64_t fg, uint64_t port, uint64_t frame, uint64_t *code)
{
    *code = tq_send(((SchFilterGraph *)(uintptr_t)fg)->queue, port, (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vsch_write_filter_input(uint64_t sch, uint64_t idx, uint64_t port)
{
    vsch_scheduler(sch)->filters[idx].best_input = port;
    return true;
}

bool vsch_get_frame(uint64_t sch, uint64_t idx, uint64_t frame, uint64_t *code, uint64_t *index)
{
    int i;
    *code = tq_receive(vsch_scheduler(sch)->filters[idx].queue, &i, (AVFrame *)(uintptr_t)frame);
    *index = i;
    return true;
}

bool vsch_store_index(uint64_t target, uint64_t index)
{
    *(unsigned *)(uintptr_t)target = index;
    return true;
}
