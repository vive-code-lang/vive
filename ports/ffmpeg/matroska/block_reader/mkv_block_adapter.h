/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mkv_block_reader.h"

typedef struct MkvBlockReader {
    MatroskaDemuxContext *demux;
    AVBufferRef *buffer;
    uint8_t *base;
    uint8_t *cursor;
    uint8_t *out;
    int out_size;
    FFIOContext input;
    MatroskaTrack *track;
    AVStream *stream;
    uint32_t sizes[256];
    int64_t position;
    MatroskaBlockMore *more;
    int more_count;
    int64_t discard_padding;
} MkvBlockReader;

static MkvBlockReader *mkv_b_reader(uint64_t host)
{
    return (MkvBlockReader *)(uintptr_t)host;
}

bool ff_vive_mkv_b_number(uint64_t host, uint64_t *status, uint64_t *number)
{
    MkvBlockReader *b = mkv_b_reader(host);
    *number = 0;
    *status = ebml_read_num(b->demux, &b->input.pub, 8, number, 1);
    return true;
}

bool ff_vive_mkv_b_select(uint64_t host, uint64_t number, uint64_t *found,
                          uint64_t *stream, uint64_t *discard)
{
    MkvBlockReader *b = mkv_b_reader(host);
    b->track = matroska_find_track_by_num(b->demux, number);
    b->stream = b->track ? b->track->stream : NULL;
    *found = b->track != NULL;
    *stream = b->stream != NULL;
    *discard = b->stream && b->stream->discard >= AVDISCARD_ALL;
    return true;
}

bool ff_vive_mkv_b_clock(uint64_t host, uint64_t *subtitle, uint64_t *scale,
                         uint64_t *delay, uint64_t *end)
{
    const MatroskaTrack *track = mkv_b_reader(host)->track;
    *subtitle = track->type == MATROSKA_TRACK_TYPE_SUBTITLE;
    *scale = av_double2int(track->time_scale);
    *delay = track->codec_delay_in_track_tb;
    *end = track->end_timecode;
    return true;
}

bool ff_vive_mkv_b_index(uint64_t host, uint64_t pos, uint64_t time)
{
    MkvBlockReader *b = mkv_b_reader(host);
    ff_reduce_index(b->demux->ctx, b->stream->index);
    av_add_index_entry(b->stream, pos, time, 0, 0, AVINDEX_KEYFRAME);
    return true;
}

bool ff_vive_mkv_b_seek(uint64_t host, uint64_t *needed, uint64_t *threshold, uint64_t *stream_key)
{
    MkvBlockReader *b = mkv_b_reader(host);
    *needed = b->demux->skip_to_keyframe;
    *threshold = b->demux->skip_to_timecode;
    *stream_key = ffstream(b->stream)->skip_to_keyframe;
    return true;
}

bool ff_vive_mkv_b_clear_skip(uint64_t host)
{
    mkv_b_reader(host)->demux->skip_to_keyframe = 0;
    return true;
}

bool ff_vive_mkv_b_laces(uint64_t host, uint64_t offset, uint64_t remaining,
                         uint64_t mode, uint64_t *status, uint64_t *count)
{
    MkvBlockReader *b = mkv_b_reader(host);
    int laces = 0;
    b->cursor = b->base + offset;
    *status = matroska_parse_laces(b->demux, &b->cursor, remaining, mode, &b->input.pub, b->sizes, &laces);
    *count = laces;
    return true;
}

bool ff_vive_mkv_b_durations(uint64_t host, uint64_t *duration, uint64_t *rate, uint64_t *ac3,
                             uint64_t *codec_rate, uint64_t *frame, uint64_t *timescale)
{
    MkvBlockReader *b = mkv_b_reader(host);
    AVCodecParameters *p = b->stream->codecpar;
    *duration = b->track->default_duration;
    *rate = av_double2int(b->track->audio.samplerate);
    *ac3 = p->codec_id == AV_CODEC_ID_AC3;
    *codec_rate = p->sample_rate;
    *frame = p->frame_size;
    *timescale = b->demux->time_scale;
    return true;
}

bool ff_vive_mkv_b_end(uint64_t host, uint64_t end)
{
    mkv_b_reader(host)->track->end_timecode = end;
    return true;
}

bool ff_vive_mkv_b_frame_kind(uint64_t host, uint64_t *decode, uint64_t *real, uint64_t *text)
{
    MkvBlockReader *b = mkv_b_reader(host);
    *decode = b->track->needs_decoding;
    *real = !!b->track->audio.buf;
    *text = b->stream->codecpar->codec_id == AV_CODEC_ID_WEBVTT;
    return true;
}

bool ff_vive_mkv_b_lace_size(uint64_t host, uint64_t index, uint64_t *size)
{
    MkvBlockReader *b = mkv_b_reader(host);
    b->out = b->cursor;
    *size = b->sizes[index];
    b->out_size = *size;
    return true;
}

bool ff_vive_mkv_b_decode(uint64_t host, uint64_t *status)
{
    MkvBlockReader *b = mkv_b_reader(host);
    *status = matroska_decode_buffer(&b->out, &b->out_size, b->track);
    return true;
}

bool ff_vive_mkv_b_detach(uint64_t host)
{
    MkvBlockReader *b = mkv_b_reader(host);
    av_assert1(b->out != b->cursor);
    b->buffer = NULL;
    return true;
}

bool ff_vive_mkv_b_real(uint64_t host, uint64_t time, uint64_t *status)
{
    MkvBlockReader *b = mkv_b_reader(host);
    *status = matroska_parse_rm_audio(b->demux, b->track, b->stream, b->out, b->out_size, time, b->position);
    return true;
}

bool ff_vive_mkv_b_text(uint64_t host, uint64_t time, uint64_t duration, uint64_t *status)
{
    MkvBlockReader *b = mkv_b_reader(host);
    *status = matroska_parse_webvtt(b->demux, b->track, b->stream, b->out, b->out_size, time, duration, b->position);
    return true;
}

bool ff_vive_mkv_b_frame(uint64_t host, uint64_t time, uint64_t duration, uint64_t key, uint64_t *status)
{
    MkvBlockReader *b = mkv_b_reader(host);
    *status = matroska_parse_frame(b->demux, b->track, b->stream, b->buffer, b->out, b->out_size,
                                    time, duration, b->position, (int)(int64_t)key,
                                    b->more, b->more_count, b->discard_padding);
    return true;
}

bool ff_vive_mkv_b_free(uint64_t host)
{
    av_free(mkv_b_reader(host)->out);
    return true;
}

bool ff_vive_mkv_b_advance(uint64_t host, uint64_t size)
{
    mkv_b_reader(host)->cursor += size;
    return true;
}

bool ff_vive_mkv_b_log(uint64_t host, uint64_t event, uint64_t number)
{
    AVFormatContext *s = mkv_b_reader(host)->demux->ctx;
    switch (event) {
    case 0: av_log(s, AV_LOG_VERBOSE, "No stream associated to TrackNumber %"PRIu64". Ignoring Block with this TrackNumber.\n", number); break;
    case 1: av_log(s, AV_LOG_ERROR, "File is broken, keyframes not correctly marked!\n"); break;
    case 2: av_log(s, AV_LOG_ERROR, "Error parsing frame sizes.\n"); break;
    }
    return true;
}
