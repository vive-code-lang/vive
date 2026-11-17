/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1, copyright 2023 Anton Khirnov. */

static SchTask *vsch_task(Scheduler *s, unsigned kind, unsigned i)
{
    switch (kind) {
    case SCH_NODE_TYPE_DEMUX:     return &s->demux[i].task;
    case SCH_NODE_TYPE_MUX:       return &s->mux[i].task;
    case SCH_NODE_TYPE_DEC:       return &s->dec[i].task;
    case SCH_NODE_TYPE_ENC:       return &s->enc[i].task;
    case SCH_NODE_TYPE_FILTER_IN: return &s->filters[i].task;
    default: av_unreachable("Invalid task node type");
    }
}

bool vsch_fanout(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t port, uint64_t *n)
{
    Scheduler *s = vsch_scheduler(sch);
    *n = kind == SCH_NODE_TYPE_DEMUX ? s->demux[idx].streams[port].nb_dst : s->dec[idx].outputs[port].nb_dst;
    return true;
}

bool vsch_allocate_finished(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t port, uint64_t *code)
{
    Scheduler *s = vsch_scheduler(sch);
    uint8_t **finished;
    unsigned n;
    switch (kind) {
    case SCH_NODE_TYPE_DEMUX:
        n = s->demux[idx].streams[port].nb_dst;
        finished = &s->demux[idx].streams[port].dst_finished;
        break;
    case SCH_NODE_TYPE_DEC:
        n = s->dec[idx].outputs[port].nb_dst;
        finished = &s->dec[idx].outputs[port].dst_finished;
        break;
    case SCH_NODE_TYPE_ENC:
        n = s->enc[idx].nb_dst;
        finished = &s->enc[idx].dst_finished;
        break;
    default: av_unreachable("Invalid fanout node type");
    }
    *finished = av_calloc(n, sizeof(**finished));
    *code = *finished ? 0 : AVERROR(ENOMEM);
    return true;
}

bool vsch_filter_sink(uint64_t sch, uint64_t idx, uint64_t port, uint64_t *tag)
{
    *tag = vsch_scheduler(sch)->filters[idx].outputs[port].dst.type;
    return true;
}

bool vsch_missing(uint64_t sch, uint64_t which, uint64_t idx, uint64_t port, uint64_t *code)
{
    Scheduler *s = vsch_scheduler(sch);
    switch (which) {
    case 0: av_log(&s->demux[idx], AV_LOG_ERROR, "Demuxer stream %u not connected to any sink\n", (unsigned)port); break;
    case 1: av_log(&s->dec[idx], AV_LOG_ERROR, "Decoder not connected to a source\n"); break;
    case 2: av_log(&s->dec[idx], AV_LOG_ERROR, "Decoder output %u not connected to any sink\n", (unsigned)port); break;
    case 3: av_log(&s->enc[idx], AV_LOG_ERROR, "Encoder not connected to a source\n"); break;
    case 4: av_log(&s->enc[idx], AV_LOG_ERROR, "Encoder not connected to any sink\n"); break;
    case 5: av_log(&s->mux[idx], AV_LOG_ERROR, "Muxer stream #%u not connected to a source\n", (unsigned)port); break;
    case 6: av_log(&s->filters[idx], AV_LOG_ERROR, "Filtergraph input %u not connected to a source\n", (unsigned)port); break;
    case 7: av_log(&s->filters[idx], AV_LOG_ERROR, "Filtergraph %u output %u not connected to a sink\n", (unsigned)idx, (unsigned)port); break;
    default: av_unreachable("Invalid connection error");
    }
    *code = AVERROR(EINVAL);
    return true;
}

bool vsch_allocate_mux_queue(uint64_t sch, uint64_t idx, uint64_t *code)
{
    SchMux *m = &vsch_scheduler(sch)->mux[idx];
    *code = queue_alloc(&m->queue, m->nb_streams, m->queue_size, QUEUE_PACKETS);
    return true;
}

bool vsch_check_graph(uint64_t sch, uint64_t *code)
{
    *code = check_acyclic(vsch_scheduler(sch));
    return true;
}

bool vsch_state(uint64_t sch, uint64_t *value)
{
    *value = vsch_scheduler(sch)->state;
    return true;
}

bool vsch_set_state(uint64_t sch, uint64_t value)
{
    Scheduler *s = vsch_scheduler(sch);
    av_assert0(value != SCH_STATE_STARTED || s->state == SCH_STATE_UNINIT);
    s->state = value;
    return true;
}

bool vsch_ready(uint64_t sch, uint64_t idx, uint64_t *n)
{
    *n = vsch_scheduler(sch)->mux[idx].nb_streams_ready;
    return true;
}

bool vsch_initialize_mux(uint64_t sch, uint64_t idx, uint64_t *code)
{
    Scheduler *s = vsch_scheduler(sch);
    *code = mux_init(s, &s->mux[idx]);
    return true;
}

bool vsch_start_task(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t *code)
{
    *code = task_start(vsch_task(vsch_scheduler(sch), kind, idx));
    return true;
}

bool vsch_stop_task(uint64_t sch, uint64_t kind, uint64_t idx, uint64_t *code)
{
    Scheduler *s = vsch_scheduler(sch);
    *code = task_stop(s, vsch_task(s, kind, idx));
    return true;
}

bool vsch_stop_scheduler(uint64_t sch)
{
    sch_stop(vsch_scheduler(sch), NULL);
    return true;
}

bool vsch_reschedule(uint64_t sch)
{
    Scheduler *s = vsch_scheduler(sch);
    pthread_mutex_lock(&s->schedule_lock);
    schedule_update_locked(s);
    pthread_mutex_unlock(&s->schedule_lock);
    return true;
}

bool vsch_terminate(uint64_t sch)
{
    atomic_store(&vsch_scheduler(sch)->terminate, 1);
    return true;
}

bool vsch_thaw(uint64_t sch, uint64_t idx)
{
    choke_demux(vsch_scheduler(sch), idx, 0);
    return true;
}

bool vsch_finish_timestamp(uint64_t sch, uint64_t target)
{
    *(int64_t *)(uintptr_t)target = trailing_dts(vsch_scheduler(sch), 1);
    return true;
}

bool vsch_clock_now(uint64_t *us)
{
    *us = av_gettime();
    return true;
}

bool vsch_finish_mutex(uint64_t sch, uint64_t acquire)
{
    pthread_mutex_t *lock = &vsch_scheduler(sch)->finish_lock;
    if (acquire) pthread_mutex_lock(lock);
    else         pthread_mutex_unlock(lock);
    return true;
}

bool vsch_finish_state(uint64_t sch, uint64_t *done, uint64_t *muxes, uint64_t *failed)
{
    Scheduler *s = vsch_scheduler(sch);
    *done = s->nb_mux_done;
    *muxes = s->nb_mux;
    *failed = s->task_failed;
    return true;
}

bool vsch_wait_deadline(uint64_t sch, uint64_t absolute)
{
    Scheduler *s = vsch_scheduler(sch);
    struct timespec tv = { .tv_sec = absolute / 1000000, .tv_nsec = (absolute % 1000000) * 1000 };
    pthread_cond_timedwait(&s->finish_cond, &s->finish_lock, &tv);
    return true;
}

bool vsch_last_stamp(uint64_t sch, uint64_t target)
{
    *(int64_t *)(uintptr_t)target = atomic_load(&vsch_scheduler(sch)->last_dts);
    return true;
}

bool vsch_task_status(uint64_t task, uint64_t *present, uint64_t *running)
{
    SchTask *t = (SchTask *)(uintptr_t)task;
    *present = !!t->parent;
    *running = t->thread_running;
    return true;
}

bool vsch_create_thread(uint64_t task, uint64_t *code)
{
    SchTask *t = (SchTask *)(uintptr_t)task;
    int ret;
    av_log(t->func_arg, AV_LOG_VERBOSE, "Starting thread...\n");
    av_assert0(!t->thread_running);
    ret = pthread_create(&t->thread, NULL, task_wrapper, t);
    if (ret) {
        av_log(t->func_arg, AV_LOG_ERROR, "pthread_create() failed: %s\n", strerror(ret));
        *code = AVERROR(ret);
    } else {
        t->thread_running = 1;
        *code = 0;
    }
    return true;
}

bool vsch_task_clean(uint64_t sch, uint64_t task, uint64_t *code)
{
    SchTask *t = (SchTask *)(uintptr_t)task;
    *code = task_cleanup(vsch_scheduler(sch), t->node);
    return true;
}

bool vsch_join_thread(uint64_t task, uint64_t *code)
{
    SchTask *t = (SchTask *)(uintptr_t)task;
    void *result;
    int err = pthread_join(t->thread, &result);
    av_assert0(!err);
    t->thread_running = 0;
    *code = (intptr_t)result;
    return true;
}

bool vsch_run_task(uint64_t task, uint64_t *code)
{
    SchTask *t = (SchTask *)(uintptr_t)task;
    int ret = t->func(t->func_arg);
    if (ret < 0)
        av_log(t->func_arg, AV_LOG_ERROR, "Task finished with error code: %d (%s)\n", ret, av_err2str(ret));
    *code = ret;
    return true;
}

bool vsch_task_failed(uint64_t task)
{
    SchTask *t = (SchTask *)(uintptr_t)task;
    Scheduler *s = t->parent;
    pthread_mutex_lock(&s->finish_lock);
    s->task_failed = 1;
    pthread_cond_signal(&s->finish_cond);
    pthread_mutex_unlock(&s->finish_lock);
    return true;
}

bool vsch_task_log_exit(uint64_t task, uint64_t code)
{
    SchTask *t = (SchTask *)(uintptr_t)task;
    int ret = (int)code;
    av_log(t->func_arg, ret < 0 ? AV_LOG_ERROR : AV_LOG_VERBOSE,
           "Terminating thread with return code %d (%s)\n", ret, ret < 0 ? av_err2str(ret) : "success");
    return true;
}
