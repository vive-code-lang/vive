/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_demux.h"

typedef struct {
    Demuxer *d;
    DemuxThreadContext *thread;
    DemuxStream *s;
    AVPacket *packet;
} FFViveDemuxPacket;
static FFViveDemuxPacket *ffdi_job(uint64_t job) { return (FFViveDemuxPacket *)(uintptr_t)job; }
bool ffdi_count(uint64_t job, uint64_t *count) { *count = ffdi_job(job)->d->f.nb_streams; return true; }
bool ffdi_select(uint64_t job, uint64_t i)
{
    FFViveDemuxPacket *j = ffdi_job(job);
    j->s = ds_from_ist(j->d->f.streams[i]);
    return true;
}
bool ffdi_heartbeat_info(uint64_t job, uint64_t *enabled, uint64_t *timed)
{
    FFViveDemuxPacket *j = ffdi_job(job);
    *enabled = !!j->d->pkt_heartbeat;
    *timed = j->packet->pts != AV_NOPTS_VALUE;
    return true;
}
bool ffdi_heartbeat_target(uint64_t job, uint64_t i, uint64_t *finished, uint64_t *sub)
{
    DemuxStream *s = ds_from_ist(ffdi_job(job)->d->f.streams[i]);
    *finished = s->finished;
    *sub = s->have_sub2video;
    return true;
}
bool ffdi_heartbeat(uint64_t job, uint64_t i, uint64_t *status)
{
    FFViveDemuxPacket *j = ffdi_job(job);
    AVPacket *p = j->d->pkt_heartbeat;
    p->pts = j->packet->pts;
    p->time_base = j->packet->time_base;
    p->opaque = (void *)(intptr_t)PKT_OPAQUE_SUB_HEARTBEAT;
    *status = (int64_t)do_send(j->d, ds_from_ist(j->d->f.streams[i]), p, 0, "heartbeat");
    return true;
}
bool ffdi_filtered(uint64_t job, uint64_t *enabled) { *enabled = !!ffdi_job(job)->s->bsf; return true; }
bool ffdi_rescale(uint64_t job)
{
    FFViveDemuxPacket *j = ffdi_job(job);
    av_packet_rescale_ts(j->packet, j->packet->time_base, j->s->bsf->time_base_in);
    return true;
}
bool ffdi_push(uint64_t job, uint64_t have, uint64_t *status)
{
    FFViveDemuxPacket *j = ffdi_job(job);
    *status = (int64_t)av_bsf_send_packet(j->s->bsf, have ? j->packet : NULL);
    return true;
}
bool ffdi_pull(uint64_t job, uint64_t *status)
{
    FFViveDemuxPacket *j = ffdi_job(job);
    *status = (int64_t)av_bsf_receive_packet(j->s->bsf, j->thread->pkt_bsf);
    return true;
}
bool ffdi_dispatch(uint64_t job, uint64_t filtered, uint64_t flags, uint64_t *status)
{
    FFViveDemuxPacket *j = ffdi_job(job);
    AVPacket *p = filtered ? j->thread->pkt_bsf : j->packet;
    if (filtered) p->time_base = j->s->bsf->time_base_out;
    *status = (int64_t)do_send(j->d, j->s, p, (unsigned)flags, filtered ? "filtered" : "demuxed");
    return true;
}
bool ffdi_unref(uint64_t job, uint64_t filtered)
{
    FFViveDemuxPacket *j = ffdi_job(job);
    av_packet_unref(filtered ? j->thread->pkt_bsf : j->packet);
    return true;
}
bool ffdi_error(uint64_t job, uint64_t stage, uint64_t status)
{
    static const char *const messages[] = { "Error submitting a packet for filtering", "Error applying bitstream filters to a packet", "Error flushing BSFs" };
    av_log(ffdi_job(job)->s, AV_LOG_ERROR, "%s: %s\n", messages[stage], av_err2str((int)status));
    return true;
}
bool ffdi_reset(uint64_t job) { av_bsf_flush(ffdi_job(job)->s->bsf); return true; }
