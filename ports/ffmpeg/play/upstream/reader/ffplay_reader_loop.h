/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
bool ffplay_reader_aborting(uint64_t job) { return ffplay_reader(job)->is->abort_request != 0; }

bool ffplay_reader_pause_input(uint64_t job, uint64_t *defer)
{
    FFplayReader *r = ffplay_reader(job);
    FFplayReadPause pause = { r->is, r->ic };
    return vive_play_read_pause((uintptr_t)&pause, (uint32_t)r->is->paused,
                               (uint32_t)r->is->last_paused, defer);
}

bool ffplay_reader_seek_requested(uint64_t job, uint64_t *target, uint64_t *rel, uint64_t *flags)
{
    VideoState *is = ffplay_reader(job)->is;
    if (!is->seek_req)
        return false;
    *target = is->seek_pos;
    *rel = is->seek_rel;
    *flags = is->seek_flags;
    return true;
}

bool ffplay_reader_seek_file(uint64_t job, uint64_t low, uint64_t target, uint64_t high,
                             uint64_t flags, uint64_t *result)
{
    *result = (int64_t)avformat_seek_file(ffplay_reader(job)->is->ic, -1, (int64_t)low,
                                          (int64_t)target, (int64_t)high, (int)flags);
    return true;
}

bool ffplay_reader_seek_warning(uint64_t job)
{
    av_log(NULL, AV_LOG_ERROR, "%s: error while seeking\n", ffplay_reader(job)->is->ic->url);
    return true;
}

bool ffplay_reader_flush(uint64_t job, uint64_t track)
{
    packet_queue_flush(reader_track(job, track)->queue);
    return true;
}

bool ffplay_reader_seeks_by_byte(uint64_t job)
{
    return ffplay_reader(job)->is->seek_flags & AVSEEK_FLAG_BYTE;
}

bool ffplay_reader_external_clock(uint64_t job, uint64_t bits)
{
    set_clock(&ffplay_reader(job)->is->extclk, av_int2double(bits), 0);
    return true;
}

bool ffplay_reader_sought(uint64_t job)
{
    VideoState *is = ffplay_reader(job)->is;
    is->seek_req = 0;
    is->queue_attachments_req = 1;
    is->eof = 0;
    return true;
}

bool ffplay_reader_single_step(uint64_t job)
{
    step_to_next_frame(ffplay_reader(job)->is);
    return true;
}

bool ffplay_reader_attachment_request(uint64_t job)
{
    return ffplay_reader(job)->is->queue_attachments_req != 0;
}

bool ffplay_reader_ref_picture(uint64_t job, uint64_t *code)
{
    FFplayReader *r = ffplay_reader(job);
    *code = (int64_t)av_packet_ref(r->pkt, &r->is->video_st->attached_pic);
    return true;
}

bool ffplay_reader_null(uint64_t job, uint64_t track, uint64_t index)
{
    packet_queue_put_nullpacket(reader_track(job, track)->queue, ffplay_reader(job)->pkt, (int)index);
    return true;
}

bool ffplay_reader_attachments_done(uint64_t job)
{
    ffplay_reader(job)->is->queue_attachments_req = 0;
    return true;
}

bool ffplay_reader_wait(uint64_t job)
{
    FFplayReader *r = ffplay_reader(job);
    SDL_LockMutex(r->wait);
    SDL_CondWaitTimeout(r->is->continue_read_thread, r->wait, 10);
    SDL_UnlockMutex(r->wait);
    return true;
}

bool ffplay_reader_repeat(uint64_t job, uint64_t *count, uint64_t *start)
{
    *count = (int64_t)loop; *start = start_time;
    return true;
}

bool ffplay_reader_set_repeat(uint64_t job, uint64_t count)
{
    loop = (int)count;
    return true;
}

bool ffplay_reader_request_seek(uint64_t job, uint64_t target)
{
    stream_seek(ffplay_reader(job)->is, (int64_t)target, 0, 0);
    return true;
}

bool ffplay_reader_autoexit(uint64_t job) { return autoexit != 0; }

bool ffplay_reader_read_frame(uint64_t job, uint64_t *result)
{
    FFplayReader *r = ffplay_reader(job);
    *result = (int64_t)av_read_frame(r->ic, r->pkt);
    return true;
}

bool ffplay_reader_input_eof(uint64_t job) { return avio_feof(ffplay_reader(job)->ic->pb) != 0; }
bool ffplay_reader_eof_sent(uint64_t job) { return ffplay_reader(job)->is->eof != 0; }

bool ffplay_reader_set_eof(uint64_t job, uint64_t value)
{
    ffplay_reader(job)->is->eof = (int)value;
    return true;
}

bool ffplay_reader_error(uint64_t job)
{
    const AVIOContext *pb = ffplay_reader(job)->ic->pb;
    return pb && pb->error;
}
