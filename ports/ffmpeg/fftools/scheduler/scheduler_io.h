/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1, copyright 2023 Anton Khirnov. Included after ffmpeg_sched.c's
 * private types and functions. The checked workers retain native queue, waiter,
 * thread, and scheduler object identity. */
static Scheduler *vsch_scheduler(uint64_t handle)
{
    return (Scheduler *)(uintptr_t)handle;
}

static SchWaiter *vsch_waiter(Scheduler *s, unsigned kind, unsigned i)
{
    return kind == SCH_NODE_TYPE_DEMUX ? &s->demux[i].waiter : &s->filters[i].waiter;
}

bool vsch_count(uint64_t sch, uint64_t kind, uint64_t *n)
{
    Scheduler *s = vsch_scheduler(sch);
    switch (kind) {
    case SCH_NODE_TYPE_DEMUX:     *n = s->nb_demux; break;
    case SCH_NODE_TYPE_MUX:       *n = s->nb_mux; break;
    case SCH_NODE_TYPE_DEC:       *n = s->nb_dec; break;
    case SCH_NODE_TYPE_ENC:       *n = s->nb_enc; break;
    case SCH_NODE_TYPE_FILTER_IN: *n = s->nb_filters; break;
    case 7:                       *n = s->nb_sq_enc; break;
    default: av_unreachable("Invalid node type");
    }
    return true;
}

bool vsch_inputs(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t *n)
{
    Scheduler *s = vsch_scheduler(sch);
    *n = kind == SCH_NODE_TYPE_MUX ? s->mux[idx].nb_streams : s->filters[idx].nb_inputs;
    return true;
}

bool vsch_outputs(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t *n)
{
    Scheduler *s = vsch_scheduler(sch);
    switch (kind) {
    case SCH_NODE_TYPE_DEMUX:      *n = s->demux[idx].nb_streams; break;
    case SCH_NODE_TYPE_DEC:        *n = s->dec[idx].nb_outputs; break;
    case SCH_NODE_TYPE_ENC:        *n = s->enc[idx].nb_dst; break;
    case SCH_NODE_TYPE_FILTER_IN:  *n = s->filters[idx].nb_outputs; break;
    default: av_unreachable("Invalid node type");
    }
    return true;
}

bool vsch_source(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t port, uint64_t *tag, uint64_t *id)
{
    Scheduler *s = vsch_scheduler(sch);
    SchedulerNode src;
    switch (kind) {
    case SCH_NODE_TYPE_MUX:        src = s->mux[idx].streams[port].src; break;
    case SCH_NODE_TYPE_DEC:        src = s->dec[idx].src; break;
    case SCH_NODE_TYPE_ENC:        src = s->enc[idx].src; break;
    case SCH_NODE_TYPE_FILTER_IN:  src = s->filters[idx].inputs[port].src; break;
    default: av_unreachable("Invalid source node type");
    }
    *tag = src.type;
    *id  = src.idx;
    return true;
}

bool vsch_destination(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t port, uint64_t *tag, uint64_t *id)
{
    Scheduler *s = vsch_scheduler(sch);
    SchedulerNode dst;
    switch (kind) {
    case SCH_NODE_TYPE_DEMUX: dst = *s->demux[idx].streams[port].dst; break;
    case SCH_NODE_TYPE_DEC:   dst = *s->dec[idx].outputs[port].dst; break;
    case SCH_NODE_TYPE_ENC:   dst = s->enc[idx].dst[port]; break;
    default: av_unreachable("Invalid destination node type");
    }
    *tag = dst.type;
    *id  = dst.idx;
    return true;
}

bool vsch_mux_stream(uint64_t sch, uint64_t idx, uint64_t port, uint64_t *finished, uint64_t *stamp)
{
    SchMuxStream *ms = &vsch_scheduler(sch)->mux[idx].streams[port];
    *finished = ms->source_finished;
    *stamp = ms->last_dts;
    return true;
}

bool vsch_input_finished(uint64_t sch, uint64_t idx, uint64_t port, uint64_t *received, uint64_t *sent)
{
    SchFilterIn *fi = &vsch_scheduler(sch)->filters[idx].inputs[port];
    *received = fi->receive_finished;
    *sent = fi->send_finished;
    return true;
}

bool vsch_best_input(uint64_t sch, uint64_t idx, uint64_t *best)
{
    *best = vsch_scheduler(sch)->filters[idx].best_input;
    return true;
}

bool vsch_next_choke(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t *flag)
{
    *flag = vsch_waiter(vsch_scheduler(sch), kind, idx)->choked_next;
    return true;
}

bool vsch_set_next(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t flag)
{
    vsch_waiter(vsch_scheduler(sch), kind, idx)->choked_next = flag;
    return true;
}

bool vsch_visit_downstream(uint64_t sch, uint64_t kind, uint64_t id)
{
    return vive_ffmpeg_sched_unchoke(sch, 1, kind, id);
}

bool vsch_cycle_error(uint64_t sch, uint64_t idx, uint64_t *code)
{
    av_log(&vsch_scheduler(sch)->filters[idx], AV_LOG_ERROR, "Transcoding graph has a cycle\n");
    *code = AVERROR(EINVAL);
    return true;
}

bool vsch_init_waiter(uint64_t sch, uint64_t kind, uint64_t idx)
{
    SchWaiter *w = vsch_waiter(vsch_scheduler(sch), kind, idx);
    w->choked_prev = atomic_load(&w->choked);
    w->choked_next = 1;
    return true;
}

bool vsch_waiter_state(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t *previous, uint64_t *following)
{
    SchWaiter *w = vsch_waiter(vsch_scheduler(sch), kind, idx);
    *previous = w->choked_prev;
    *following = w->choked_next;
    return true;
}

bool vsch_set_waiter(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t choked)
{
    waiter_set(vsch_waiter(vsch_scheduler(sch), kind, idx), choked);
    return true;
}

bool vsch_choke_queue(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t choked)
{
    Scheduler *s = vsch_scheduler(sch);
    ThreadQueue *q;
    switch (kind) {
    case SCH_NODE_TYPE_DEC: q = s->dec[idx].queue; break;
    case SCH_NODE_TYPE_ENC: q = s->enc[idx].queue; break;
    case SCH_NODE_TYPE_FILTER_IN: q = s->filters[idx].queue; break;
    default: av_unreachable("Invalid queue node type");
    }
    tq_choke(q, choked);
    return true;
}

bool vsch_exited(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t *done)
{
    Scheduler *s = vsch_scheduler(sch);
    *done = kind == SCH_NODE_TYPE_DEMUX ? s->demux[idx].task_exited : s->filters[idx].task_exited;
    return true;
}

bool vsch_terminating(uint64_t sch, uint64_t *flag)
{
    *flag = atomic_load(&vsch_scheduler(sch)->terminate);
    return true;
}

bool vsch_publish_stamp(uint64_t sch, uint64_t stamp)
{
    atomic_store(&vsch_scheduler(sch)->last_dts, (int64_t)stamp);
    return true;
}
