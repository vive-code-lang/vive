/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
static const FFplayTrack *reader_track(uint64_t job, uint64_t track)
{
    return &ffplay_reader(job)->tracks[track];
}

bool ffplay_reader_index(uint64_t job, uint64_t track, uint64_t *value)
{
    *value = (int64_t)*reader_track(job, track)->index;
    return true;
}

bool ffplay_reader_queue_counts(uint64_t job, uint64_t track, uint64_t *index, uint64_t *stopped,
                                uint64_t *cover, uint64_t *packets, uint64_t *duration,
                                uint64_t *num, uint64_t *den)
{
    const FFplayTrack *t = reader_track(job, track);
    const PacketQueue *q = t->queue;
    const AVStream *st = *t->stream;
    *index = (int64_t)*t->index;
    *cover = st && (st->disposition & AV_DISPOSITION_ATTACHED_PIC);
    *num = st ? st->time_base.num : 0;
    *den = st ? st->time_base.den : 0;
    *stopped = q->abort_request;
    *packets = q->nb_packets;
    *duration = q->duration;
    return true;
}

bool ffplay_reader_queue_sizes(uint64_t job, uint64_t *infinite, uint64_t *video,
                               uint64_t *audio, uint64_t *subs, uint64_t *max, uint64_t *min)
{
    const VideoState *is = ffplay_reader(job)->is;
    *infinite = (int64_t)infinite_buffer;
    *video = is->videoq.size;
    *audio = is->audioq.size;
    *subs = is->subtitleq.size;
    *max = MAX_QUEUE_SIZE;
    *min = MIN_FRAMES;
    return true;
}

bool ffplay_reader_attached(uint64_t job, uint64_t track)
{
    const AVStream *st = *reader_track(job, track)->stream;
    return st && (st->disposition & AV_DISPOSITION_ATTACHED_PIC);
}

bool ffplay_reader_active(uint64_t job, uint64_t track)
{
    return *reader_track(job, track)->stream != NULL;
}

bool ffplay_reader_decoder_serials(uint64_t job, uint64_t track, uint64_t *finished, uint64_t *serial)
{
    const FFplayTrack *t = reader_track(job, track);
    *finished = t->decoder->finished;
    *serial = t->queue->serial;
    return true;
}

bool ffplay_reader_frames_left(uint64_t job, uint64_t track, uint64_t *count)
{
    *count = frame_queue_nb_remaining(reader_track(job, track)->frames);
    return true;
}

bool ffplay_reader_paused(uint64_t job) { return ffplay_reader(job)->is->paused != 0; }

bool ffplay_reader_read_clock(uint64_t job, uint64_t *pts, uint64_t *dts, uint64_t *origin,
                              uint64_t *num, uint64_t *den, uint64_t *start, uint64_t *span)
{
    FFplayReader *r = ffplay_reader(job);
    const AVStream *st = r->ic->streams[r->pkt->stream_index];
    *pts = r->pkt->pts; *dts = r->pkt->dts; *origin = st->start_time;
    *num = st->time_base.num; *den = st->time_base.den;
    *start = start_time; *span = duration;
    return true;
}

bool ffplay_reader_packet_index(uint64_t job, uint64_t *index)
{
    *index = ffplay_reader(job)->pkt->stream_index;
    return true;
}

bool ffplay_reader_status_enabled(uint64_t job) { return show_status != 0; }

static AVStream *reader_packet_stream(uint64_t job)
{
    FFplayReader *r = ffplay_reader(job);
    return r->ic->streams[r->pkt->stream_index];
}

bool ffplay_reader_metadata_changed(uint64_t job)
{
    return reader_packet_stream(job)->event_flags & AVSTREAM_EVENT_FLAG_METADATA_UPDATED;
}

bool ffplay_reader_print_metadata(uint64_t job)
{
    char label[96];
    fprintf(stderr, "\033[2K\r");
    snprintf(label, sizeof(label), "\r  New metadata for stream %d", ffplay_reader(job)->pkt->stream_index);
    dump_dictionary(NULL, reader_packet_stream(job)->metadata, label, "    ", AV_LOG_INFO);
    return true;
}

bool ffplay_reader_clear_metadata(uint64_t job)
{
    reader_packet_stream(job)->event_flags &= ~AVSTREAM_EVENT_FLAG_METADATA_UPDATED;
    return true;
}

bool ffplay_reader_queue_packet(uint64_t job, uint64_t track)
{
    packet_queue_put(reader_track(job, track)->queue, ffplay_reader(job)->pkt);
    return true;
}

bool ffplay_reader_release_packet(uint64_t job)
{
    av_packet_unref(ffplay_reader(job)->pkt);
    return true;
}
