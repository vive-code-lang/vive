/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1, copyright 2023 Anton Khirnov. */

bool vsch_append_destination(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t port, uint64_t dst, uint64_t *code)
{
    Scheduler *s = vsch_scheduler(sch);
    SchedulerNode node = *(SchedulerNode *)(uintptr_t)dst;
    SchedulerNode **edges;
    unsigned *count;
    int ret;
    switch (kind) {
    case SCH_NODE_TYPE_DEMUX:
        av_assert0(idx < s->nb_demux && port < s->demux[idx].nb_streams);
        edges = &s->demux[idx].streams[port].dst;
        count = &s->demux[idx].streams[port].nb_dst;
        break;
    case SCH_NODE_TYPE_DEC:
        av_assert0(idx < s->nb_dec && port < s->dec[idx].nb_outputs);
        edges = &s->dec[idx].outputs[port].dst;
        count = &s->dec[idx].outputs[port].nb_dst;
        break;
    case SCH_NODE_TYPE_ENC:
        av_assert0(idx < s->nb_enc);
        edges = &s->enc[idx].dst;
        count = &s->enc[idx].nb_dst;
        break;
    case SCH_NODE_TYPE_FILTER_OUT:
        av_assert0(idx < s->nb_filters && port < s->filters[idx].nb_outputs);
        av_assert0(!s->filters[idx].outputs[port].dst.type);
        s->filters[idx].outputs[port].dst = node;
        *code = 0;
        return true;
    default: av_unreachable("Invalid source node type");
    }
    ret = GROW_ARRAY(*edges, *count);
    if (ret >= 0)
        (*edges)[*count - 1] = node;
    *code = ret;
    return true;
}

bool vsch_set_source(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t port, uint64_t src)
{
    Scheduler *s = vsch_scheduler(sch);
    SchedulerNode *target;
    switch (kind) {
    case SCH_NODE_TYPE_MUX:
        av_assert0(idx < s->nb_mux && port < s->mux[idx].nb_streams);
        target = &s->mux[idx].streams[port].src;
        break;
    case SCH_NODE_TYPE_DEC:
        av_assert0(idx < s->nb_dec);
        target = &s->dec[idx].src;
        break;
    case SCH_NODE_TYPE_ENC:
        av_assert0(idx < s->nb_enc);
        target = &s->enc[idx].src;
        break;
    case SCH_NODE_TYPE_FILTER_IN:
        av_assert0(idx < s->nb_filters && port < s->filters[idx].nb_inputs);
        target = &s->filters[idx].inputs[port].src;
        break;
    default: av_unreachable("Invalid destination node type");
    }
    av_assert0(!target->type);
    *target = *(SchedulerNode *)(uintptr_t)src;
    return true;
}

bool vsch_invalid_connection(void)
{
    av_assert0(0);
    return true;
}

bool vsch_stream_end(uint64_t sch, uint64_t idx, uint64_t port, uint64_t *code)
{
    Scheduler *s = vsch_scheduler(sch);
    SchDemux *d = &s->demux[idx];
    *code = demux_send_for_stream(s, d, &d->streams[port], NULL, 0);
    return true;
}

bool vsch_close_target(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t port, uint64_t i, uint64_t *code)
{
    Scheduler *s = vsch_scheduler(sch);
    if (kind == SCH_NODE_TYPE_DEC) {
        SchDecOutput *out = &s->dec[idx].outputs[port];
        *code = dec_send_to_dst(s, out->dst[i], &out->dst_finished[i], NULL);
    } else {
        SchEnc *e = &s->enc[idx];
        *code = enc_send_to_dst(s, e->dst[i], &e->dst_finished[i], NULL);
    }
    return true;
}

bool vsch_unblock_decoder(uint64_t sch, uint64_t idx)
{
    av_thread_message_queue_set_err_recv(vsch_scheduler(sch)->dec[idx].queue_end_ts, AVERROR_EOF);
    return true;
}

bool vsch_receive_finish(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t port)
{
    Scheduler *s = vsch_scheduler(sch);
    ThreadQueue *q;
    switch (kind) {
    case SCH_NODE_TYPE_MUX: q = s->mux[idx].queue; break;
    case SCH_NODE_TYPE_DEC: q = s->dec[idx].queue; break;
    case SCH_NODE_TYPE_ENC: q = s->enc[idx].queue; break;
    case SCH_NODE_TYPE_FILTER_IN: q = s->filters[idx].queue; break;
    default: av_unreachable("Invalid queue node type");
    }
    tq_receive_finish(q, port);
    return true;
}

bool vsch_mux_closed(uint64_t sch, uint64_t idx, uint64_t port)
{
    vsch_scheduler(sch)->mux[idx].streams[port].source_finished = 1;
    return true;
}

bool vsch_finished_mux(uint64_t sch)
{
    Scheduler *s = vsch_scheduler(sch);
    pthread_mutex_lock(&s->finish_lock);
    av_assert0(s->nb_mux_done < s->nb_mux);
    s->nb_mux_done++;
    pthread_cond_signal(&s->finish_cond);
    pthread_mutex_unlock(&s->finish_lock);
    return true;
}

bool vsch_task_exited(uint64_t sch, uint64_t kind, uint64_t idx)
{
    Scheduler *s = vsch_scheduler(sch);
    pthread_mutex_lock(&s->schedule_lock);
    if (kind == SCH_NODE_TYPE_DEMUX) s->demux[idx].task_exited = 1;
    else                             s->filters[idx].task_exited = 1;
    schedule_update_locked(s);
    pthread_mutex_unlock(&s->schedule_lock);
    return true;
}

bool vsch_filter_output(uint64_t sch, uint64_t idx, uint64_t port, uint64_t *kind, uint64_t *target, uint64_t *stream)
{
    SchedulerNode dst = vsch_scheduler(sch)->filters[idx].outputs[port].dst;
    *kind = dst.type;
    *target = dst.idx;
    *stream = dst.idx_stream;
    return true;
}

bool vsch_heartbeat_targets(uint64_t ms, uint64_t *count)
{
    *count = ((SchMuxStream *)(uintptr_t)ms)->nb_sub_heartbeat_dst;
    return true;
}

bool vsch_heartbeat_props(uint64_t mux, uint64_t pkt, uint64_t *code)
{
    *code = av_packet_copy_props(((SchMux *)(uintptr_t)mux)->sub_heartbeat_pkt, (AVPacket *)(uintptr_t)pkt);
    return true;
}

bool vsch_heartbeat_send(uint64_t sch, uint64_t mux, uint64_t ms, uint64_t index)
{
    SchMuxStream *stream = (SchMuxStream *)(uintptr_t)ms;
    ThreadQueue *q = vsch_scheduler(sch)->dec[stream->sub_heartbeat_dst[index]].queue;
    tq_send(q, 0, ((SchMux *)(uintptr_t)mux)->sub_heartbeat_pkt);
    return true;
}
