/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_mux.h"
typedef struct {
    Muxer *mux;
    MuxThreadContext *thread;
    MuxStream *s;
    AVPacket *packet;
} FFViveMuxPacket;
static FFViveMuxPacket *ffmo_job(uint64_t j) { return (FFViveMuxPacket *)(uintptr_t)j; }
static AVPacket *ffmo_packet(FFViveMuxPacket *j, uint64_t source)
{
    if (!source) return NULL;
    if (source == 1) return j->packet;
    if (source == 2) return j->s->bsf_pkt;
    return j->mux->sq_pkt;
}
bool ffmo_encoded(uint64_t job, uint64_t *enabled) { *enabled = !!ffmo_job(job)->s->ost.enc; return true; }
bool ffmo_streamcopy(uint64_t job, uint64_t *status)
{
    FFViveMuxPacket *j = ffmo_job(job);
    *status = (int64_t)of_streamcopy(&j->mux->of, &j->s->ost, j->packet);
    return true;
}
bool ffmo_drop_input(uint64_t job) { av_packet_unref(ffmo_job(job)->packet); return true; }
bool ffmo_key(uint64_t job, uint64_t *key) { *key = !!(ffmo_job(job)->packet->flags & AV_PKT_FLAG_KEY); return true; }
bool ffmo_heartbeat(uint64_t job, uint64_t *status)
{
    FFViveMuxPacket *j = ffmo_job(job);
    AVPacket *hb = j->thread->fix_sub_duration_pkt;
    hb->opaque = (void *)(intptr_t)PKT_OPAQUE_FIX_SUB_DURATION;
    hb->pts = j->packet->pts;
    hb->time_base = j->packet->time_base;
    *status = (int64_t)sch_mux_sub_heartbeat(j->mux->sch, j->mux->sch_idx, j->s->sch_idx, hb);
    return true;
}
bool ffmo_filtered(uint64_t job, uint64_t *filtered) { *filtered = !!ffmo_job(job)->s->bsf_ctx; return true; }
bool ffmo_rescale(uint64_t job)
{
    FFViveMuxPacket *j = ffmo_job(job);
    av_packet_rescale_ts(j->packet, j->packet->time_base, j->s->bsf_ctx->time_base_in);
    return true;
}
bool ffmo_push(uint64_t job, uint64_t have, uint64_t *code)
{
    FFViveMuxPacket *j = ffmo_job(job);
    *code = (int64_t)av_bsf_send_packet(j->s->bsf_ctx, have ? j->packet : NULL);
    return true;
}
bool ffmo_pull(uint64_t job, uint64_t *code)
{
    MuxStream *s = ffmo_job(job)->s;
    *code = (int64_t)av_bsf_receive_packet(s->bsf_ctx, s->bsf_pkt);
    return true;
}
bool ffmo_timebase(uint64_t job)
{
    MuxStream *s = ffmo_job(job)->s;
    s->bsf_pkt->time_base = s->bsf_ctx->time_base_out;
    return true;
}
bool ffmo_error(uint64_t job, uint64_t stage, uint64_t status, uint64_t *strict)
{
    OutputStream *ost = &ffmo_job(job)->s->ost;
    if (stage == 1) av_log(ost, AV_LOG_ERROR, "Error applying bitstream filters to a packet: %s", av_err2str((int)status));
    else {
        const char *operation = stage == 0 ? "submitting a packet for bitstream filtering" :
                                stage == 2 ? "submitting a packet to the muxer" :
                                stage == 3 ? "copying a stream packet" : "sending a subtitle heartbeat";
        av_log(ost, AV_LOG_ERROR, "Error %s: %s\n", operation, av_err2str((int)status));
    }
    *strict = exit_on_error;
    return true;
}
bool ffmo_queued(uint64_t job, uint64_t *queued) { *queued = ffmo_job(job)->s->sq_idx_mux >= 0; return true; }
bool ffmo_queue_send(uint64_t job, uint64_t source, uint64_t *status)
{
    FFViveMuxPacket *j = ffmo_job(job);
    *status = (int64_t)sq_send(j->mux->sq_mux, j->s->sq_idx_mux, SQPKT(ffmo_packet(j, source)));
    return true;
}
bool ffmo_queue_receive(uint64_t job, uint64_t *status)
{
    Muxer *mux = ffmo_job(job)->mux;
    *status = (int64_t)sq_receive(mux->sq_mux, -1, SQPKT(mux->sq_pkt));
    return true;
}
bool ffmo_write(uint64_t job, uint64_t stream, uint64_t source, uint64_t *status)
{
    FFViveMuxPacket *j = ffmo_job(job);
    OutputStream *s = source == 3 ? j->mux->of.streams[stream] : &j->s->ost;
    *status = (int64_t)write_packet(j->mux, s, ffmo_packet(j, source));
    return true;
}
