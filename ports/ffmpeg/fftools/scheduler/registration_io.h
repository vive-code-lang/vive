/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1, copyright 2023 Anton Khirnov. */

bool vsch_new_scheduler(uint64_t *sch)
{
    Scheduler *s = av_mallocz(sizeof(*s));
    if (s) {
        s->class = &scheduler_class;
        s->sdp_auto = 1;
    }
    *sch = (uintptr_t)s;
    return true;
}

bool vsch_init_lock(uint64_t sch, uint64_t field, uint64_t *error)
{
    Scheduler *s = vsch_scheduler(sch);
    switch (field) {
    case 0: *error = pthread_mutex_init(&s->schedule_lock, NULL); break;
    case 1: *error = pthread_mutex_init(&s->mux_ready_lock, NULL); break;
    case 2: *error = pthread_mutex_init(&s->finish_lock, NULL); break;
    default: *error = pthread_cond_init(&s->finish_cond, NULL); break;
    }
    return true;
}

bool vsch_dispose(uint64_t sch)
{
    Scheduler *s = vsch_scheduler(sch);
    sch_free(&s);
    return true;
}

bool vsch_grow_node(uint64_t sch, uint64_t kind, uint64_t *code, uint64_t *idx)
{
    Scheduler *s = vsch_scheduler(sch);
    switch (kind) {
    case SCH_NODE_TYPE_DEMUX:
        *idx = s->nb_demux;
        *code = GROW_ARRAY(s->demux, s->nb_demux);
        break;
    case SCH_NODE_TYPE_MUX:
        *idx = s->nb_mux;
        *code = GROW_ARRAY(s->mux, s->nb_mux);
        break;
    case SCH_NODE_TYPE_DEC:
        *idx = s->nb_dec;
        *code = GROW_ARRAY(s->dec, s->nb_dec);
        break;
    case SCH_NODE_TYPE_ENC:
        *idx = s->nb_enc;
        *code = GROW_ARRAY(s->enc, s->nb_enc);
        break;
    case SCH_NODE_TYPE_FILTER_IN:
        *idx = s->nb_filters;
        *code = GROW_ARRAY(s->filters, s->nb_filters);
        break;
    case 7:
        *idx = s->nb_sq_enc;
        *code = GROW_ARRAY(s->sq_enc, s->nb_sq_enc);
        break;
    default: av_unreachable("Invalid registration node type");
    }
    return true;
}

bool vsch_bind_task(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t args, uint64_t size)
{
    Scheduler *s = vsch_scheduler(sch);
    VSchTaskArgs *a = (VSchTaskArgs *)(uintptr_t)args;
    switch (kind) {
    case SCH_NODE_TYPE_DEMUX: s->demux[idx].class = &sch_demux_class; break;
    case SCH_NODE_TYPE_MUX:
        s->mux[idx].class = &sch_mux_class;
        s->mux[idx].init = a->init;
        s->mux[idx].queue_size = size;
        break;
    case SCH_NODE_TYPE_DEC: s->dec[idx].class = &sch_dec_class; break;
    case SCH_NODE_TYPE_ENC:
        s->enc[idx].class = &sch_enc_class;
        s->enc[idx].open_cb = a->open;
        s->enc[idx].sq_idx[0] = s->enc[idx].sq_idx[1] = -1;
        break;
    case SCH_NODE_TYPE_FILTER_IN: s->filters[idx].class = &sch_fg_class; break;
    default: av_unreachable("Invalid registration node type");
    }
    task_init(s, vsch_task(s, kind, idx), kind, idx, a->run, a->context);
    return true;
}

bool vsch_sdp_auto(uint64_t sch, uint64_t allowed)
{
    vsch_scheduler(sch)->sdp_auto &= (int)allowed;
    return true;
}

bool vsch_scratch_item(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t *code)
{
    Scheduler *s = vsch_scheduler(sch);
    int ok;
    switch (kind) {
    case SCH_NODE_TYPE_DEMUX: ok = !!(s->demux[idx].send_pkt = av_packet_alloc()); break;
    case SCH_NODE_TYPE_DEC: ok = !!(s->dec[idx].send_frame = av_frame_alloc()); break;
    case SCH_NODE_TYPE_ENC: ok = !!(s->enc[idx].send_pkt = av_packet_alloc()); break;
    case 7: ok = !!(s->sq_enc[idx].frame = av_frame_alloc()); break;
    default: av_unreachable("Invalid scratch item type");
    }
    *code = ok ? 0 : AVERROR(ENOMEM);
    return true;
}

bool vsch_create_waiter(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t *code)
{
    *code = waiter_init(vsch_waiter(vsch_scheduler(sch), kind, idx));
    return true;
}

bool vsch_add_dec_output(uint64_t sch, uint64_t idx, uint64_t *code)
{
    *code = sch_add_dec_output(vsch_scheduler(sch), idx);
    return true;
}

bool vsch_create_node_queue(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t streams, uint64_t *code)
{
    Scheduler *s = vsch_scheduler(sch);
    switch (kind) {
    case SCH_NODE_TYPE_DEC: *code = queue_alloc(&s->dec[idx].queue, streams, 0, QUEUE_PACKETS); break;
    case SCH_NODE_TYPE_ENC: *code = queue_alloc(&s->enc[idx].queue, streams, 0, QUEUE_FRAMES); break;
    case SCH_NODE_TYPE_FILTER_IN: *code = queue_alloc(&s->filters[idx].queue, streams, 0, QUEUE_FRAMES); break;
    default: av_unreachable("Invalid queue type");
    }
    return true;
}

bool vsch_create_end_queue(uint64_t sch, uint64_t idx, uint64_t *code)
{
    *code = av_thread_message_queue_alloc(&vsch_scheduler(sch)->dec[idx].queue_end_ts, 1, sizeof(Timestamp));
    return true;
}

bool vsch_create_ports(uint64_t sch, uint64_t idx, uint64_t incoming, uint64_t n, uint64_t *code)
{
    SchFilterGraph *fg = &vsch_scheduler(sch)->filters[idx];
    if (incoming) {
        fg->inputs = av_calloc(n, sizeof(*fg->inputs));
        if (fg->inputs) fg->nb_inputs = n;
        *code = fg->inputs ? 0 : AVERROR(ENOMEM);
    } else {
        fg->outputs = av_calloc(n, sizeof(*fg->outputs));
        if (fg->outputs) fg->nb_outputs = n;
        *code = fg->outputs ? 0 : AVERROR(ENOMEM);
    }
    return true;
}

bool vsch_grow_port(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t *code, uint64_t *port)
{
    Scheduler *s = vsch_scheduler(sch);
    switch (kind) {
    case SCH_NODE_TYPE_DEMUX:
        *port = s->demux[idx].nb_streams;
        *code = GROW_ARRAY(s->demux[idx].streams, s->demux[idx].nb_streams);
        break;
    case SCH_NODE_TYPE_MUX:
        *port = s->mux[idx].nb_streams;
        *code = GROW_ARRAY(s->mux[idx].streams, s->mux[idx].nb_streams);
        break;
    case SCH_NODE_TYPE_DEC:
        *port = s->dec[idx].nb_outputs;
        *code = GROW_ARRAY(s->dec[idx].outputs, s->dec[idx].nb_outputs);
        break;
    default: av_unreachable("Invalid port owner");
    }
    return true;
}

bool vsch_create_fifo(uint64_t sch, uint64_t idx, uint64_t port, uint64_t *code)
{
    SchMuxStream *ms = &vsch_scheduler(sch)->mux[idx].streams[port];
    ms->pre_mux_queue.fifo = av_fifo_alloc2(8, sizeof(AVPacket *), 0);
    *code = ms->pre_mux_queue.fifo ? 0 : AVERROR(ENOMEM);
    return true;
}

bool vsch_initial_stamp(uint64_t sch, uint64_t idx, uint64_t port)
{
    vsch_scheduler(sch)->mux[idx].streams[port].last_dts = AV_NOPTS_VALUE;
    return true;
}

bool vsch_sync_alloc(uint64_t sch, uint64_t idx, uint64_t size, uint64_t logctx, uint64_t *code)
{
    SchSyncQueue *sq = &vsch_scheduler(sch)->sq_enc[idx];
    sq->sq = sq_alloc(SYNC_QUEUE_FRAMES, size, (void *)(uintptr_t)logctx);
    *code = sq->sq ? 0 : AVERROR(ENOMEM);
    return true;
}

bool vsch_sync_init_lock(uint64_t sch, uint64_t idx, uint64_t *code)
{
    *code = AVERROR(pthread_mutex_init(&vsch_scheduler(sch)->sq_enc[idx].lock, NULL));
    return true;
}

bool vsch_append_sync_encoder(uint64_t sch, uint64_t sq, uint64_t enc, uint64_t *code)
{
    SchSyncQueue *q = &vsch_scheduler(sch)->sq_enc[sq];
    int ret = GROW_ARRAY(q->enc_idx, q->nb_enc_idx);
    if (ret >= 0) q->enc_idx[q->nb_enc_idx - 1] = enc;
    *code = ret;
    return true;
}

bool vsch_sync_add_stream(uint64_t sch, uint64_t sq, uint64_t limiting, uint64_t *stream)
{
    *stream = sq_add_stream(vsch_scheduler(sch)->sq_enc[sq].sq, limiting);
    return true;
}

bool vsch_store_sync_stream(uint64_t sch, uint64_t sq, uint64_t enc, uint64_t stream)
{
    SchEnc *e = &vsch_scheduler(sch)->enc[enc];
    e->sq_idx[0] = sq;
    e->sq_idx[1] = stream;
    return true;
}

bool vsch_sync_limit(uint64_t sch, uint64_t sq, uint64_t stream, uint64_t max)
{
    sq_limit_frames(vsch_scheduler(sch)->sq_enc[sq].sq, stream, max);
    return true;
}

bool vsch_append_heartbeat(uint64_t sch, uint64_t mux, uint64_t port, uint64_t dec, uint64_t *code)
{
    Scheduler *s = vsch_scheduler(sch);
    SchMuxStream *ms = &s->mux[mux].streams[port];
    int ret = GROW_ARRAY(ms->sub_heartbeat_dst, ms->nb_sub_heartbeat_dst);
    if (ret >= 0) {
        av_assert0(dec < s->nb_dec);
        ms->sub_heartbeat_dst[ms->nb_sub_heartbeat_dst - 1] = dec;
    }
    *code = ret;
    return true;
}

bool vsch_heartbeat_allocated(uint64_t sch, uint64_t mux, uint64_t *present)
{
    *present = !!vsch_scheduler(sch)->mux[mux].sub_heartbeat_pkt;
    return true;
}

bool vsch_heartbeat_alloc(uint64_t sch, uint64_t mux, uint64_t *code)
{
    SchMux *m = &vsch_scheduler(sch)->mux[mux];
    m->sub_heartbeat_pkt = av_packet_alloc();
    *code = m->sub_heartbeat_pkt ? 0 : AVERROR(ENOMEM);
    return true;
}

bool vsch_make_queue(uint64_t target, uint64_t n, uint64_t size, uint64_t frames, uint64_t *code)
{
    ThreadQueue *q;
    if (frames) av_assert0(size <= DEFAULT_FRAME_THREAD_QUEUE_SIZE);
    q = tq_alloc(n, size, frames ? THREAD_QUEUE_FRAMES : THREAD_QUEUE_PACKETS);
    if (q) *(ThreadQueue **)(uintptr_t)target = q;
    *code = q ? 0 : AVERROR(ENOMEM);
    return true;
}
