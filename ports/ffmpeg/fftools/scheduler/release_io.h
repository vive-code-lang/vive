/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1, copyright 2023 Anton Khirnov. */

bool vsch_release_edges(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t port)
{
    Scheduler *s = vsch_scheduler(sch);
    if (kind == SCH_NODE_TYPE_DEMUX) {
        SchDemuxStream *stream = &s->demux[idx].streams[port];
        av_freep(&stream->dst);
        av_freep(&stream->dst_finished);
    } else {
        SchDecOutput *out = &s->dec[idx].outputs[port];
        av_freep(&out->dst);
        av_freep(&out->dst_finished);
    }
    return true;
}

bool vsch_release_decoder_queue(uint64_t sch, uint64_t idx)
{
    SchDec *d = &vsch_scheduler(sch)->dec[idx];
    tq_free(&d->queue);
    av_thread_message_queue_free(&d->queue_end_ts);
    return true;
}

bool vsch_has_fifo(uint64_t sch, uint64_t idx, uint64_t port, uint64_t *allocated)
{
    *allocated = !!vsch_scheduler(sch)->mux[idx].streams[port].pre_mux_queue.fifo;
    return true;
}

bool vsch_drain_fifo(uint64_t sch, uint64_t idx, uint64_t port, uint64_t *present, uint64_t *pkt)
{
    AVFifo *fifo = vsch_scheduler(sch)->mux[idx].streams[port].pre_mux_queue.fifo;
    AVPacket *p = NULL;
    *present = av_fifo_read(fifo, &p, 1) >= 0;
    *pkt = (uintptr_t)p;
    return true;
}

bool vsch_release_fifo(uint64_t sch, uint64_t idx, uint64_t port)
{
    av_fifo_freep2(&vsch_scheduler(sch)->mux[idx].streams[port].pre_mux_queue.fifo);
    return true;
}

bool vsch_release_heartbeat(uint64_t sch, uint64_t idx, uint64_t port)
{
    av_freep(&vsch_scheduler(sch)->mux[idx].streams[port].sub_heartbeat_dst);
    return true;
}

bool vsch_release_node(uint64_t sch, uint64_t kind, uint64_t idx)
{
    Scheduler *s = vsch_scheduler(sch);
    switch (kind) {
    case SCH_NODE_TYPE_DEMUX: {
        SchDemux *d = &s->demux[idx];
        av_freep(&d->streams);
        av_packet_free(&d->send_pkt);
        waiter_uninit(&d->waiter);
        break;
    }
    case SCH_NODE_TYPE_MUX: {
        SchMux *m = &s->mux[idx];
        av_freep(&m->streams);
        av_packet_free(&m->sub_heartbeat_pkt);
        tq_free(&m->queue);
        break;
    }
    case SCH_NODE_TYPE_DEC:
        av_freep(&s->dec[idx].outputs);
        av_frame_free(&s->dec[idx].send_frame);
        break;
    case SCH_NODE_TYPE_ENC: {
        SchEnc *e = &s->enc[idx];
        tq_free(&e->queue);
        av_packet_free(&e->send_pkt);
        av_freep(&e->dst);
        av_freep(&e->dst_finished);
        break;
    }
    case 7: {
        SchSyncQueue *q = &s->sq_enc[idx];
        sq_free(&q->sq);
        av_frame_free(&q->frame);
        pthread_mutex_destroy(&q->lock);
        av_freep(&q->enc_idx);
        break;
    }
    case SCH_NODE_TYPE_FILTER_IN: {
        SchFilterGraph *f = &s->filters[idx];
        tq_free(&f->queue);
        av_freep(&f->inputs);
        av_freep(&f->outputs);
        waiter_uninit(&f->waiter);
        break;
    }
    default: av_unreachable("Invalid node owner");
    }
    return true;
}

bool vsch_release_nodes(uint64_t sch, uint64_t kind)
{
    Scheduler *s = vsch_scheduler(sch);
    switch (kind) {
    case SCH_NODE_TYPE_DEMUX: av_freep(&s->demux); break;
    case SCH_NODE_TYPE_MUX: av_freep(&s->mux); break;
    case SCH_NODE_TYPE_DEC: av_freep(&s->dec); break;
    case SCH_NODE_TYPE_ENC: av_freep(&s->enc); break;
    case 7: av_freep(&s->sq_enc); break;
    case SCH_NODE_TYPE_FILTER_IN: av_freep(&s->filters); break;
    default: av_unreachable("Invalid node owner");
    }
    return true;
}

bool vsch_clear_filter_task(uint64_t fg)
{
    SchFilterGraph *f = (SchFilterGraph *)(uintptr_t)fg;
    memset(&f->task, 0, sizeof(f->task));
    return true;
}

bool vsch_free_filter_queue(uint64_t fg)
{
    tq_free(&((SchFilterGraph *)(uintptr_t)fg)->queue);
    return true;
}

bool vsch_free_filter_ports(uint64_t fg, uint64_t outputs)
{
    SchFilterGraph *f = (SchFilterGraph *)(uintptr_t)fg;
    if (outputs) {
        av_freep(&f->outputs);
        f->nb_outputs = 0;
    } else {
        av_freep(&f->inputs);
        f->nb_inputs = 0;
    }
    return true;
}

bool vsch_removed_filter(uint64_t fg)
{
    ((SchFilterGraph *)(uintptr_t)fg)->task_exited = 1;
    return true;
}

bool vsch_release_scheduler(uint64_t sch, uint64_t address)
{
    Scheduler *s = vsch_scheduler(sch);
    av_freep(&s->sdp_filename);
    pthread_mutex_destroy(&s->schedule_lock);
    pthread_mutex_destroy(&s->mux_ready_lock);
    pthread_mutex_destroy(&s->finish_lock);
    pthread_cond_destroy(&s->finish_cond);
    av_freep((Scheduler **)(uintptr_t)address);
    return true;
}

bool vsch_graph_memory(uint64_t count, uint64_t is_stack, uint64_t *ptr)
{
    *ptr = (uintptr_t)av_malloc_array(count, is_stack ? sizeof(SchedulerNode) : sizeof(uint8_t));
    return true;
}

bool vsch_traverse(uint64_t sch, uint64_t seen, uint64_t stack, uint64_t count, uint64_t *code)
{
    return vive_ffmpeg_sched_acyclic(sch, (uint8_t *)(uintptr_t)seen, count,
                                     (uint8_t *)(uintptr_t)stack, count * sizeof(SchedulerNode), count, code);
}

bool vsch_free_memory(uint64_t ptr)
{
    av_free((void *)(uintptr_t)ptr);
    return true;
}

bool vsch_init_choke(uint64_t waiter)
{
    atomic_init(&((SchWaiter *)(uintptr_t)waiter)->choked, 0);
    return true;
}

bool vsch_init_waiter_lock(uint64_t waiter, uint64_t cond, uint64_t *code)
{
    SchWaiter *w = (SchWaiter *)(uintptr_t)waiter;
    int ret = cond ? pthread_cond_init(&w->cond, NULL) : pthread_mutex_init(&w->lock, NULL);
    *code = AVERROR(ret);
    return true;
}
