/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_mux_output.h"

typedef struct FFMuxOutputPacket {
    Muxer *mux;
    MuxStream *stream;
    AVPacket *packet;
} FFMuxOutputPacket;

static inline FFMuxOutputPacket *ffout_job(uint64_t job)
{
    return (FFMuxOutputPacket *)(uintptr_t)job;
}

static int mux_fixup_ts(Muxer *, MuxStream *, AVPacket *);

bool ffout_seek_size(uint64_t io, uint64_t *size)
{
    *size = avio_size((AVIOContext *)(uintptr_t)io);
    return true;
}

bool ffout_tell(uint64_t io, uint64_t *size)
{
    *size = avio_tell((AVIOContext *)(uintptr_t)io);
    return true;
}

bool ffout_bounds(uint64_t job, uint64_t *io, uint64_t *limit)
{
    Muxer *mux = ffout_job(job)->mux;
    *io = (uintptr_t)mux->fc->pb;
    *limit = mux->limit_filesize;
    return true;
}

bool ffout_publish_size(uint64_t job, uint64_t size)
{
    atomic_store(&ffout_job(job)->mux->last_filesize, (int64_t)size);
    return true;
}

bool ffout_timestamps(uint64_t job, uint64_t *status)
{
    FFMuxOutputPacket *p = ffout_job(job);
    *status = (int64_t)mux_fixup_ts(p->mux, p->stream, p->packet);
    return true;
}

bool ffout_count(uint64_t job, uint64_t *sequence, uint64_t *record)
{
    FFMuxOutputPacket *p = ffout_job(job);
    MuxStream *ms = p->stream;
    ms->data_size_mux += p->packet->size;
    *sequence = atomic_fetch_add(&ms->ost.packets_written, 1);
    p->packet->stream_index = ms->ost.index;
    *record = !!ms->stats.io;
    return true;
}

bool ffout_record(uint64_t job, uint64_t sequence)
{
    FFMuxOutputPacket *p = ffout_job(job);
    enc_stats_write(&p->stream->ost, &p->stream->stats, NULL, p->packet, sequence);
    return true;
}

bool ffout_interleave(uint64_t job, uint64_t *status)
{
    FFMuxOutputPacket *p = ffout_job(job);
    *status = (int64_t)av_interleaved_write_frame(p->mux->fc, p->packet);
    return true;
}

bool ffout_packet_error(uint64_t job, uint64_t status)
{
    av_log(&ffout_job(job)->stream->ost, AV_LOG_ERROR,
           "Error submitting a packet to the muxer: %s\n", av_err2str((int)status));
    return true;
}

bool ffout_unref_packet(uint64_t job)
{
    av_packet_unref(ffout_job(job)->packet);
    return true;
}

bool ffout_drop_clocks(uint64_t packet)
{
    AVPacket *p = (AVPacket *)(uintptr_t)packet;
    p->pts = p->dts = AV_NOPTS_VALUE;
    return true;
}

bool ffout_audio_duration(uint64_t stream, uint64_t packet, uint64_t *frames, uint64_t *fallback)
{
    AVCodecParameters *par = ((MuxStream *)(uintptr_t)stream)->ost.st->codecpar;
    *frames = (int64_t)av_get_audio_frame_duration2(par, ((AVPacket *)(uintptr_t)packet)->size);
    *fallback = (int64_t)par->frame_size;
    return true;
}

bool ffout_rescale_audio(uint64_t stream, uint64_t packet, uint64_t count)
{
    MuxStream *ms = (MuxStream *)(uintptr_t)stream;
    AVPacket *p = (AVPacket *)(uintptr_t)packet;
    AVStream *st = ms->ost.st;
    p->pts = p->dts = av_rescale_delta(p->time_base, p->dts,
                                       (AVRational){1, st->codecpar->sample_rate}, (int)count,
                                       &ms->ts_rescale_delta_last, st->time_base);
    p->duration = av_rescale_q(p->duration, p->time_base, st->time_base);
    return true;
}

bool ffout_rescale_packet(uint64_t stream, uint64_t packet)
{
    AVPacket *p = (AVPacket *)(uintptr_t)packet;
    AVRational target = ((MuxStream *)(uintptr_t)stream)->ost.st->time_base;
    av_packet_rescale_ts(p, p->time_base, target);
    return true;
}

bool ffout_thread_zero(uint64_t thread)
{
    memset((void *)(uintptr_t)thread, 0, sizeof(MuxThreadContext));
    return true;
}

static AVPacket **ffout_slot(uint64_t thread, uint64_t slot)
{
    MuxThreadContext *mt = (MuxThreadContext *)(uintptr_t)thread;
    return slot ? &mt->fix_sub_duration_pkt : &mt->pkt;
}

bool ffout_thread_packet(uint64_t thread, uint64_t slot, uint64_t *ready)
{
    AVPacket **packet = ffout_slot(thread, slot);
    *packet = av_packet_alloc();
    *ready = !!*packet;
    return true;
}

bool ffout_thread_release(uint64_t thread, uint64_t slot)
{
    av_packet_free(ffout_slot(thread, slot));
    return true;
}
