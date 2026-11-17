/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1, copyright 2023 Anton Khirnov. */

bool vsch_start_mux_thread(uint64_t mux, uint64_t *code)
{
    *code = task_start(&((SchMux *)(uintptr_t)mux)->task);
    return true;
}

bool vsch_mux_streams(uint64_t mux, uint64_t *n)
{
    *n = ((SchMux *)(uintptr_t)mux)->nb_streams;
    return true;
}

bool vsch_mux_at(uint64_t mux, uint64_t port, uint64_t *ms)
{
    *ms = (uintptr_t)&((SchMux *)(uintptr_t)mux)->streams[port];
    return true;
}

bool vsch_peek_packet(uint64_t ms, uint64_t *available, uint64_t *pkt)
{
    AVPacket *p = NULL;
    *available = av_fifo_peek(((SchMuxStream *)(uintptr_t)ms)->pre_mux_queue.fifo, &p, 1, 0) >= 0;
    *pkt = (uintptr_t)p;
    return true;
}

bool vsch_raw_dts(uint64_t pkt, uint64_t *ts)
{
    *ts = ((AVPacket *)(uintptr_t)pkt)->dts;
    return true;
}

bool vsch_compare_dts(uint64_t a, uint64_t b, uint64_t *order)
{
    AVPacket *left = (AVPacket *)(uintptr_t)a;
    AVPacket *right = (AVPacket *)(uintptr_t)b;
    *order = av_compare_ts(left->dts, left->time_base, right->dts, right->time_base);
    return true;
}

bool vsch_read_packet(uint64_t ms, uint64_t *pkt)
{
    AVPacket *p;
    int ret = av_fifo_read(((SchMuxStream *)(uintptr_t)ms)->pre_mux_queue.fifo, &p, 1);
    av_assert0(ret >= 0);
    *pkt = (uintptr_t)p;
    return true;
}

bool vsch_release_packet(uint64_t pkt)
{
    AVPacket *p = (AVPacket *)(uintptr_t)pkt;
    av_packet_free(&p);
    return true;
}

bool vsch_record_eof(uint64_t ms)
{
    ((SchMuxStream *)(uintptr_t)ms)->init_eof = 1;
    return true;
}

bool vsch_publish_mux(uint64_t mux)
{
    atomic_store(&((SchMux *)(uintptr_t)mux)->mux_started, 1);
    return true;
}

bool vsch_init_callback(uint64_t mux, uint64_t *code)
{
    SchMux *m = (SchMux *)(uintptr_t)mux;
    *code = m->init(m->task.func_arg);
    return true;
}

bool vsch_mux_initialized(uint64_t sch, uint64_t *ready, uint64_t *total)
{
    Scheduler *s = vsch_scheduler(sch);
    *ready = ++s->nb_mux_ready;
    *total = s->nb_mux;
    return true;
}

bool vsch_sdp_enabled(uint64_t sch, uint64_t *value)
{
    Scheduler *s = vsch_scheduler(sch);
    *value = s->sdp_filename || s->sdp_auto;
    return true;
}

bool vsch_write_sdp(uint64_t sch, uint64_t *code)
{
    Scheduler *s = vsch_scheduler(sch);
    int ret = print_sdp(s->sdp_filename);
    if (ret < 0)
        av_log(s, AV_LOG_ERROR, "Error writing the SDP.\n");
    *code = ret;
    return true;
}

bool vsch_mux_by_id(uint64_t sch, uint64_t id, uint64_t *mux)
{
    *mux = (uintptr_t)&vsch_scheduler(sch)->mux[id];
    return true;
}

bool vsch_mux_begin(uint64_t mux, uint64_t *code)
{
    *code = mux_task_start((SchMux *)(uintptr_t)mux);
    return true;
}

bool vsch_stream_ready(uint64_t mux, uint64_t *ready, uint64_t *total)
{
    SchMux *m = (SchMux *)(uintptr_t)mux;
    av_assert0(m->nb_streams_ready < m->nb_streams);
    *ready = ++m->nb_streams_ready;
    *total = m->nb_streams;
    return true;
}

bool vsch_clear_sdp_name(uint64_t sch)
{
    av_freep(&vsch_scheduler(sch)->sdp_filename);
    return true;
}

bool vsch_copy_sdp_name(uint64_t sch, uint64_t name, uint64_t *allocated)
{
    Scheduler *s = vsch_scheduler(sch);
    s->sdp_filename = av_strdup((const char *)(uintptr_t)name);
    *allocated = s->sdp_filename != NULL;
    return true;
}
