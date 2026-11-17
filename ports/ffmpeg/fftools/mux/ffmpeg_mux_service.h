/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg's mux packet, output stream and scheduler bindings. */
#include "vive_ffmpeg_mux.h"

typedef struct {
    Muxer *mux;
    MuxThreadContext mt;
    OutputStream *ost;
} FFViveMux;
static FFViveMux *ffmx_job(uint64_t w) { return (FFViveMux *)(uintptr_t)w; }
bool ffmx_initialize(uint64_t job, uint64_t *status)
{
    *status = (int64_t)mux_thread_init(&ffmx_job(job)->mt);
    return true;
}
bool ffmx_name(uint64_t job) { thread_set_name(ffmx_job(job)->mux); return true; }
bool ffmx_receive(uint64_t job, uint64_t *status, uint64_t *stream)
{
    FFViveMux *j = ffmx_job(job);
    *status = (int64_t)sch_mux_receive(j->mux->sch, j->mux->of.index, j->mt.pkt);
    *stream = (int64_t)j->mt.pkt->stream_index;
    return true;
}
bool ffmx_route(uint64_t job, uint64_t stream)
{
    FFViveMux *j = ffmx_job(job);
    j->ost = j->mux->of.streams[j->mux->sch_stream_idx[stream]];
    j->mt.pkt->stream_index = j->ost->index;
    j->mt.pkt->flags &= ~AV_PKT_FLAG_TRUSTED;
    return true;
}
bool ffmx_filter(uint64_t job, uint64_t has_packet, uint64_t *status, uint64_t *ended)
{
    FFViveMux *j = ffmx_job(job);
    int done = 0;
    *status = (int64_t)mux_packet_filter(j->mux, &j->mt, j->ost, has_packet ? j->mt.pkt : NULL, &done);
    *ended = done;
    return true;
}
bool ffmx_unref(uint64_t job) { av_packet_unref(ffmx_job(job)->mt.pkt); return true; }
bool ffmx_finish_stream(uint64_t job, uint64_t stream)
{
    Muxer *mux = ffmx_job(job)->mux;
    sch_mux_receive_finish(mux->sch, mux->of.index, (int)stream);
    return true;
}
bool ffmx_message(uint64_t job, uint64_t event)
{
    static const char *const messages[] = {"All streams finished\n", "Muxer returned EOF\n", "Error muxing a packet\n"};
    av_log(ffmx_job(job)->mux, event == 2 ? AV_LOG_ERROR : AV_LOG_VERBOSE, "%s", messages[event]);
    return true;
}
bool ffmx_release(uint64_t job) { mux_thread_uninit(&ffmx_job(job)->mt); return true; }
