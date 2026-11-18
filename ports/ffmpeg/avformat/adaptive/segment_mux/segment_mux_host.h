/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include "vive_segment_mux.h"

static int segment_start(AVFormatContext *s, int write_header);
static int segment_end(AVFormatContext *s, int write_trailer, int is_last);

typedef struct SegmentWriteJob {
    AVFormatContext *s;
    SegmentContext *seg;
    AVStream *st;
    AVPacket *pkt;
} SegmentWriteJob;

#define JOB(ref) ((SegmentWriteJob *)(uintptr_t)(ref))

bool ff_vive_smx_extra(uint64_t ref)
{
    SegmentWriteJob *j = JOB(ref);
    AVCodecParameters *p = j->st->codecpar;
    if (!p->extradata_size) {
        size_t n;
        const uint8_t *data = av_packet_get_side_data(j->pkt, AV_PKT_DATA_NEW_EXTRADATA, &n);
        if (data && n) {
            if (ff_alloc_extradata(p, n) < 0)
                av_log(j->s, AV_LOG_WARNING, "Unable to add extradata to stream. Output segments may be invalid.\n");
            else
                memcpy(p->extradata, data, n);
        }
    }
    return true;
}

bool ff_vive_smx_schedule(uint64_t ref, uint64_t *times, uint64_t *frames, uint64_t *clock,
                          uint64_t *count, uint64_t *duration)
{
    const SegmentContext *seg = JOB(ref)->seg;
    /* Zero represents an absent list, including the distinction from
     * a present list whose final cut point has already passed. */
    *times = seg->times ? 1U + seg->nb_times : 0;
    *frames = seg->frames ? 1U + seg->nb_frames : 0;
    *clock = seg->use_clocktime;
    *count = seg->segment_count;
    *duration = seg->time;
    return true;
}

bool ff_vive_smx_forced(uint64_t ref, uint64_t frames, uint64_t i, uint64_t *value)
{
    const SegmentContext *seg = JOB(ref)->seg;
    *value = frames ? seg->frames[i] : seg->times[i];
    return true;
}

bool ff_vive_smx_clock(uint64_t ref, uint64_t *seconds, uint64_t *micros, uint64_t *offset,
                       uint64_t *last, uint64_t *wrap)
{
    const SegmentContext *seg = JOB(ref)->seg;
    int64_t now = av_gettime();
    time_t sec = now / 1000000;
    struct tm t;
    localtime_r(&sec, &t);
    *seconds = t.tm_hour * 3600 + t.tm_min * 60 + t.tm_sec;
    *micros = now % 1000000;
    *offset = seg->clocktime_offset;
    *last = seg->last_val;
    *wrap = seg->clocktime_wrap_duration;
    return true;
}

bool ff_vive_smx_clock_value(uint64_t ref, uint64_t value, uint64_t cut)
{
    JOB(ref)->seg->last_val = value;
    if (cut)
        JOB(ref)->seg->cut_pending = 1;
    return true;
}

bool ff_vive_smx_criteria(uint64_t ref, uint64_t *first, uint64_t *start, uint64_t *min_duration,
                          uint64_t *delta, uint64_t *count, uint64_t *segment_count, uint64_t *pending)
{
    const SegmentContext *seg = JOB(ref)->seg;
    *first = seg->reference_stream_first_pts;
    *start = seg->cur_entry.start_pts;
    *min_duration = seg->min_seg_duration;
    *delta = seg->time_delta;
    *count = seg->frame_count;
    *segment_count = seg->segment_frame_count;
    *pending = seg->cut_pending;
    return true;
}

bool ff_vive_smx_first(uint64_t ref, uint64_t value)
{
    JOB(ref)->seg->reference_stream_first_pts = value;
    return true;
}

bool ff_vive_smx_scale(uint64_t ref, uint64_t value, uint64_t inverse, uint64_t *result)
{
    AVRational tb = JOB(ref)->st->time_base;
    *result = inverse ? av_rescale_q(value, AV_TIME_BASE_Q, tb) : av_rescale_q(value, tb, AV_TIME_BASE_Q);
    return true;
}

bool ff_vive_smx_compare(uint64_t ref, uint64_t pts, uint64_t boundary, uint64_t *order)
{
    *order = av_compare_ts(pts, JOB(ref)->st->time_base, boundary, AV_TIME_BASE_Q);
    return true;
}

bool ff_vive_smx_entry_state(uint64_t ref, uint64_t *last_duration, uint64_t *end_time)
{
    const SegmentListEntry *e = &JOB(ref)->seg->cur_entry;
    *last_duration = e->last_duration;
    *end_time = av_double2int(e->end_time);
    return true;
}
bool ff_vive_smx_end_time(uint64_t ref, uint64_t bits)
{
    JOB(ref)->seg->cur_entry.end_time = av_int2double(bits);
    return true;
}
bool ff_vive_smx_close(uint64_t ref, uint64_t *status)
{
    *status = segment_end(JOB(ref)->s, JOB(ref)->seg->individual_header_trailer, 0);
    return true;
}
bool ff_vive_smx_open(uint64_t ref, uint64_t *status)
{
    *status = segment_start(JOB(ref)->s, JOB(ref)->seg->individual_header_trailer);
    return true;
}
bool ff_vive_smx_index(uint64_t ref, uint64_t *idx, uint64_t *wrap, uint64_t *turns)
{
    const SegmentContext *seg = JOB(ref)->seg;
    *idx = seg->segment_idx;
    *wrap = seg->segment_idx_wrap;
    *turns = seg->segment_idx_wrap_nb;
    return true;
}
bool ff_vive_smx_start_entry(uint64_t ref, uint64_t index, uint64_t time, uint64_t pts)
{
    SegmentContext *seg = JOB(ref)->seg;
    seg->cut_pending = 0;
    seg->cur_entry.index = index;
    seg->cur_entry.start_time = seg->cur_entry.end_time = av_int2double(time);
    seg->cur_entry.start_pts = pts;
    return true;
}
bool ff_vive_smx_last_duration(uint64_t ref, uint64_t duration)
{
    JOB(ref)->seg->cur_entry.last_duration = duration;
    return true;
}
bool ff_vive_smx_timestamps(uint64_t ref, uint64_t *reset, uint64_t *offset, uint64_t *start, uint64_t *interleave)
{
    const SegmentContext *seg = JOB(ref)->seg;
    *reset = seg->reset_timestamps;
    *offset = seg->initial_offset;
    *start = seg->cur_entry.start_pts;
    *interleave = !!ffofmt(seg->avf->oformat)->interleave_packet;
    return true;
}

bool ff_vive_smx_trace(uint64_t ref, uint64_t point)
{
    const SegmentWriteJob *j = JOB(ref);
    AVFormatContext *s = j->s;
    const SegmentContext *seg = j->seg;
    const AVPacket *pkt = j->pkt;
    const AVStream *st = j->st;
    if (!point) {
        ff_dlog(s, "packet stream:%d pts:%s pts_time:%s duration_time:%s is_key:%d frame:%d\n",
                pkt->stream_index, av_ts2str(pkt->pts), av_ts2timestr(pkt->pts, &st->time_base),
                av_ts2timestr(pkt->duration, &st->time_base), pkt->flags & AV_PKT_FLAG_KEY,
                pkt->stream_index == seg->reference_stream_index ? seg->frame_count : -1);
    } else {
        if (!seg->segment_frame_count)
            av_log(s, AV_LOG_VERBOSE, "segment:'%s' starts with packet stream:%d pts:%s pts_time:%s frame:%d\n",
                   seg->avf->url, pkt->stream_index, av_ts2str(pkt->pts), av_ts2timestr(pkt->pts, &st->time_base), seg->frame_count);
        av_log(s, AV_LOG_DEBUG, "stream:%d start_pts_time:%s pts:%s pts_time:%s dts:%s dts_time:%s",
               pkt->stream_index, av_ts2timestr(seg->cur_entry.start_pts, &AV_TIME_BASE_Q), av_ts2str(pkt->pts),
               av_ts2timestr(pkt->pts, &st->time_base), av_ts2str(pkt->dts), av_ts2timestr(pkt->dts, &st->time_base));
    }
    return true;
}

bool ff_vive_smx_write(uint64_t ref, uint64_t pts, uint64_t dts, uint64_t interleave, uint64_t *status)
{
    SegmentWriteJob *j = JOB(ref);
    j->pkt->pts = pts;
    j->pkt->dts = dts;
    av_log(j->s, AV_LOG_DEBUG, " -> pts:%s pts_time:%s dts:%s dts_time:%s\n",
           av_ts2str(j->pkt->pts), av_ts2timestr(j->pkt->pts, &j->st->time_base),
           av_ts2str(j->pkt->dts), av_ts2timestr(j->pkt->dts, &j->st->time_base));
    *status = ff_write_chained(j->seg->avf, j->pkt->stream_index, j->pkt, j->s, interleave);
    return true;
}
bool ff_vive_smx_counted(uint64_t ref)
{
    JOB(ref)->seg->segment_frame_count++;
    JOB(ref)->seg->frame_count++;
    return true;
}

static int seg_write_packet(AVFormatContext *s, AVPacket *pkt)
{
    SegmentContext *seg = s->priv_data;
    AVStream *st = s->streams[pkt->stream_index];
    SegmentWriteJob job = { s, seg, st, pkt };
    uint64_t status;
    av_assert0(vive_segment_mux_packet((uintptr_t)&job, seg->avf && seg->avf->pb,
               pkt->pts, pkt->dts, pkt->duration, pkt->stream_index == seg->reference_stream_index,
               pkt->flags & AV_PKT_FLAG_KEY, seg->break_non_keyframes, seg->write_empty,
               st->time_base.num, st->time_base.den, AVERROR(EINVAL), &status));
    return (int)status;
}
#undef JOB

bool ff_vive_smx_type(uint64_t ref, uint64_t i, uint64_t *type, uint64_t *attached)
{
    AVStream *st = ((AVFormatContext *)(uintptr_t)ref)->streams[i];
    *type = st->codecpar->codec_type;
    *attached = st->disposition & AV_DISPOSITION_ATTACHED_PIC;
    return true;
}
bool ff_vive_smx_match(uint64_t ref, uint64_t i, uint64_t *result)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)ref;
    SegmentContext *seg = s->priv_data;
    *result = avformat_match_stream_specifier(s, s->streams[i], seg->reference_stream_specifier);
    return true;
}
bool ff_vive_smx_no_match(uint64_t ref)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)ref;
    SegmentContext *seg = s->priv_data;
    av_log(s, AV_LOG_ERROR, "Could not select stream matching identifier '%s'\n", seg->reference_stream_specifier);
    return true;
}
static int select_reference_stream(AVFormatContext *s)
{
    SegmentContext *seg = s->priv_data;
    uint64_t rc, idx;
    av_assert0(vive_segment_mux_reference((uintptr_t)s, !strcmp(seg->reference_stream_specifier, "auto"),
                                         s->nb_streams, AVERROR(EINVAL), &rc, &idx));
    seg->reference_stream_index = idx;
    return (int)rc;
}

typedef struct SegmentSchedule {
    void *log;
    const char *text;
    char *scratch;
    int *count, **frames;
    int64_t **times;
} SegmentSchedule;

bool ff_vive_smx_allocate(uint64_t ref, uint64_t frames, uint64_t count, uint64_t *ok)
{
    SegmentSchedule *j = (SegmentSchedule *)(uintptr_t)ref;
    *j->count = count;
    if (frames)
        *ok = !!(*j->frames = av_malloc_array(count, sizeof(**j->frames)));
    else
        *ok = !!(*j->times = av_malloc_array(count, sizeof(**j->times)));
    return true;
}
bool ff_vive_smx_parse_time(uint64_t ref, uint64_t offset, uint64_t length, uint64_t *status, uint64_t *value)
{
    SegmentSchedule *j = (SegmentSchedule *)(uintptr_t)ref;
    int64_t t = 0;
    j->scratch[offset + length] = 0;
    *status = av_parse_time(&t, j->scratch + offset, 1);
    *value = t;
    return true;
}
bool ff_vive_smx_save(uint64_t ref, uint64_t frames, uint64_t i, uint64_t value)
{
    SegmentSchedule *j = (SegmentSchedule *)(uintptr_t)ref;
    if (frames)
        (*j->frames)[i] = value;
    else
        (*j->times)[i] = value;
    return true;
}
bool ff_vive_smx_option_error(uint64_t ref, uint64_t frames, uint64_t error, uint64_t start,
                              uint64_t len, uint64_t value, uint64_t previous)
{
    SegmentSchedule *j = (SegmentSchedule *)(uintptr_t)ref;
    if (frames) {
        switch (error) {
        case 0: av_log(j->log, AV_LOG_ERROR, "Could not allocate forced frames array\n"); break;
        case 1: av_log(j->log, AV_LOG_ERROR, "Empty frame specification in frame list %s\n", j->text); break;
        case 2: av_log(j->log, AV_LOG_ERROR, "Invalid argument '%s', must be a positive integer < INT_MAX\n", j->text + start); break;
        case 3: av_log(j->log, AV_LOG_ERROR, "Specified frame %d is smaller than the last frame %d\n", (int)value, (int)previous); break;
        }
    } else {
        switch (error) {
        case 0: av_log(j->log, AV_LOG_ERROR, "Could not allocate forced times array\n"); break;
        case 1: av_log(j->log, AV_LOG_ERROR, "Empty time specification in times list %s\n", j->text); break;
        case 2: av_log(j->log, AV_LOG_ERROR, "Invalid time duration specification '%.*s' in times list %s\n", (int)len, j->text + start, j->text); break;
        case 3: av_log(j->log, AV_LOG_ERROR, "Specified time %f is smaller than the last time %f\n", (float)(int64_t)value / 1000000, (float)(int64_t)previous / 1000000); break;
        }
    }
    return true;
}
static int parse_times(void *log, int64_t **times, int *count, const char *text)
{
    SegmentSchedule j = { .log = log, .text = text, .scratch = av_strdup(text), .count = count, .times = times };
    uint64_t status;
    if (!j.scratch)
        return AVERROR(ENOMEM);
    av_assert0(vive_segment_mux_schedule_list((uintptr_t)&j, (const uint8_t *)text, strlen(text), 0,
                                             AVERROR(ENOMEM), AVERROR(EINVAL), &status));
    av_free(j.scratch);
    return (int)status;
}
static int parse_frames(void *log, int **frames, int *count, const char *text)
{
    SegmentSchedule j = { .log = log, .text = text, .count = count, .frames = frames };
    uint64_t status;
    av_assert0(vive_segment_mux_schedule_list((uintptr_t)&j, (const uint8_t *)text, strlen(text), 1,
                                             AVERROR(ENOMEM), AVERROR(EINVAL), &status));
    return (int)status;
}

bool ff_vive_smx_put(uint64_t io, const uint8_t *text, size_t len)
{
    avio_write((AVIOContext *)(uintptr_t)io, text, len);
    return true;
}
bool ff_vive_smx_real(uint64_t io, uint64_t bits)
{
    avio_printf((AVIOContext *)(uintptr_t)io, "%f", av_int2double(bits));
    return true;
}
bool ff_vive_smx_concat(uint64_t io, uint64_t log, uint64_t filename)
{
    const char *name = (const char *)(uintptr_t)filename;
    char *buf = NULL;
    if (av_escape(&buf, name, NULL, AV_ESCAPE_MODE_AUTO, AV_ESCAPE_FLAG_WHITESPACE) < 0) {
        av_log((void *)(uintptr_t)log, AV_LOG_WARNING, "Error writing list entry '%s' in list file\n", name);
        return true;
    }
    avio_printf((AVIOContext *)(uintptr_t)io, "file %s\n", buf);
    av_free(buf);
    return true;
}
static void segment_list_print_entry(AVIOContext *out, ListType type, const SegmentListEntry *e, void *log)
{
    av_assert0(vive_segment_mux_list_entry((uintptr_t)out, (uintptr_t)log, (uintptr_t)e->filename,
               (const uint8_t *)e->filename, strlen(e->filename), type, av_double2int(e->start_time), av_double2int(e->end_time)));
}
