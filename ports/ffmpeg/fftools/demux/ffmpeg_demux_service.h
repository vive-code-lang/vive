/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native libavformat, scheduler and packet operations for the input worker. */
#include "vive_ffmpeg_demux.h"

typedef struct {
    Demuxer *d;
    DemuxThreadContext dt;
    DemuxStream *stream;
} FFViveDemux;

static FFViveDemux *ffdm_job(uint64_t j) { return (FFViveDemux *)(uintptr_t)j; }
bool ffdm_initialize(uint64_t job, uint64_t *status)
{
    *status = (int64_t)demux_thread_init(&ffdm_job(job)->dt);
    return true;
}
bool ffdm_begin(uint64_t job)
{
    Demuxer *d = ffdm_job(job)->d;
    thread_set_name(&d->f);
    discard_unused_programs(&d->f);
    d->read_started = 1;
    d->wallclock_start = av_gettime_relative();
    return true;
}
bool ffdm_read(uint64_t job, uint64_t *status)
{
    FFViveDemux *j = ffdm_job(job);
    *status = (int64_t)av_read_frame(j->d->f.ctx, j->dt.pkt_demux);
    return true;
}
bool ffdm_sleep(void) { av_usleep(10000); return true; }
bool ffdm_failed(uint64_t job, uint64_t status, uint64_t eof, uint64_t *strict, uint64_t *looping)
{
    Demuxer *d = ffdm_job(job)->d;
    if (status == eof) av_log(d, AV_LOG_VERBOSE, "EOF while reading input\n");
    else av_log(d, AV_LOG_ERROR, "Error during demuxing: %s\n", av_err2str((int)status));
    *strict = exit_on_error;
    *looping = d->loop != 0;
    return true;
}
bool ffdm_flush(uint64_t job, uint64_t *status)
{
    FFViveDemux *j = ffdm_job(job);
    *status = (int64_t)demux_bsf_flush(j->d, &j->dt);
    return true;
}
bool ffdm_send_loop(uint64_t job, uint64_t *status)
{
    FFViveDemux *j = ffdm_job(job);
    j->dt.pkt_demux->stream_index = -1;
    *status = (int64_t)sch_demux_send(j->d->sch, j->d->f.index, j->dt.pkt_demux, 0);
    return true;
}
bool ffdm_seek(uint64_t job, uint64_t *status)
{
    FFViveDemux *j = ffdm_job(job);
    *status = (int64_t)seek_to_start(j->d, (Timestamp){.ts = j->dt.pkt_demux->pts, .tb = j->dt.pkt_demux->time_base});
    return true;
}
bool ffdm_info(uint64_t job, uint64_t *missing, uint64_t *discarded, uint64_t *finished, uint64_t *corrupt, uint64_t *strict)
{
    FFViveDemux *j = ffdm_job(job);
    InputFile *f = &j->d->f;
    AVPacket *pkt = j->dt.pkt_demux;
    if (do_pkt_dump)
        av_pkt_dump_log2(NULL, AV_LOG_INFO, pkt, do_hex_dump, f->ctx->streams[pkt->stream_index]);
    j->stream = pkt->stream_index < f->nb_streams ? ds_from_ist(f->streams[pkt->stream_index]) : NULL;
    *missing = !j->stream;
    *discarded = j->stream && j->stream->discard;
    *finished = j->stream && j->stream->finished;
    *corrupt = !!(pkt->flags & AV_PKT_FLAG_CORRUPT);
    *strict = exit_on_error;
    return true;
}
bool ffdm_skip(uint64_t job) { FFViveDemux *j = ffdm_job(job); report_new_stream(j->d, j->dt.pkt_demux); return true; }
bool ffdm_corrupt(uint64_t job)
{
    FFViveDemux *j = ffdm_job(job);
    av_log(j->d, exit_on_error ? AV_LOG_FATAL : AV_LOG_WARNING, "corrupt input packet in stream %d\n", j->dt.pkt_demux->stream_index);
    return true;
}
bool ffdm_unref(uint64_t job) { av_packet_unref(ffdm_job(job)->dt.pkt_demux); return true; }
bool ffdm_process(uint64_t job, uint64_t *status, uint64_t *flags)
{
    FFViveDemux *j = ffdm_job(job);
    unsigned send_flags = 0;
    *status = (int64_t)input_packet_process(j->d, j->dt.pkt_demux, &send_flags);
    *flags = send_flags;
    return true;
}
bool ffdm_rate(uint64_t job, uint64_t *enabled) { *enabled = ffdm_job(job)->d->readrate != 0; return true; }
bool ffdm_wait_rate(uint64_t job) { readrate_sleep(ffdm_job(job)->d); return true; }
bool ffdm_send(uint64_t job, uint64_t flags, uint64_t *status)
{
    FFViveDemux *j = ffdm_job(job);
    *status = (int64_t)demux_send(j->d, &j->dt, j->stream, j->dt.pkt_demux, (unsigned)flags);
    return true;
}
bool ffdm_release(uint64_t job) { demux_thread_uninit(&ffdm_job(job)->dt); return true; }
