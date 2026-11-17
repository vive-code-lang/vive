/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "binary_abi.h"

typedef int64_t (*SeekTimestampReader)(AVFormatContext *, int, int64_t *, int64_t);

typedef struct SeekBinary {
    AVFormatContext *s;
    int stream;
    const FFInputFormat *format;
    AVStream *reference;
    SeekTimestampReader read;
} SeekBinary;

static SeekBinary *sb_job(uint64_t job)
{
    return (SeekBinary *)(uintptr_t)job;
}

bool ff_vive_sb_stamp(uint64_t job, uint64_t position, uint64_t limit, uint64_t *actual, uint64_t *raw)
{
    SeekBinary *b = sb_job(job);
    int64_t where = (int64_t)position;
    *raw = b->read(b->s, b->stream, &where, (int64_t)limit);
    *actual = where;
    return true;
}

bool ff_vive_sb_wrap(uint64_t job, uint64_t raw, uint64_t *timestamp)
{
    SeekBinary *b = sb_job(job);
    *timestamp = ff_wrap_timestamp(b->s->streams[b->stream], (int64_t)raw);
    return true;
}

bool ff_vive_sb_size(uint64_t job, uint64_t *size)
{
    *size = avio_size(sb_job(job)->s->pb);
    return true;
}

bool ff_vive_sb_data(uint64_t job, uint64_t *position)
{
    *position = ffformatcontext(sb_job(job)->s)->data_offset;
    return true;
}

bool ff_vive_sb_open(uint64_t job, uint64_t *indexed)
{
    SeekBinary *b = sb_job(job);
    b->reference = b->s->streams[b->stream];
    *indexed = ffstream(b->reference)->index_entries != NULL;
    return true;
}

bool ff_vive_sb_index(uint64_t job, uint64_t target, uint64_t flags, uint64_t upper, uint64_t *result)
{
    AVStream *st = sb_job(job)->reference;
    int index = av_index_search_timestamp(st, (int64_t)target, (int)flags);
    if (upper)
        av_assert0(index < ffstream(st)->nb_index_entries);
    *result = index;
    return true;
}

bool ff_vive_sb_entry(uint64_t job, uint64_t index, uint64_t *pos, uint64_t *stamp, uint64_t *distance)
{
    const AVIndexEntry *entry = &ffstream(sb_job(job)->reference)->index_entries[index];
    *pos = entry->pos;
    *stamp = entry->timestamp;
    *distance = entry->min_distance;
    return true;
}

bool ff_vive_sb_reader(uint64_t job)
{
    SeekBinary *b = sb_job(job);
    b->read = b->format->read_timestamp;
    return true;
}

bool ff_vive_sb_seek(uint64_t job, uint64_t pos, uint64_t *result)
{
    *result = avio_seek(sb_job(job)->s->pb, (int64_t)pos, SEEK_SET);
    return true;
}

bool ff_vive_sb_flush(uint64_t job)
{
    ff_read_frame_flush(sb_job(job)->s);
    return true;
}

bool ff_vive_sb_update(uint64_t job, uint64_t stamp)
{
    SeekBinary *b = sb_job(job);
    avpriv_update_cur_dts(b->s, b->reference, (int64_t)stamp);
    return true;
}

bool ff_vive_sb_start(uint64_t job, uint64_t frame, uint64_t target)
{
    SeekBinary *b = sb_job(job);
    av_log(b->s, AV_LOG_TRACE, frame ? "read_seek: %d %s\n" : "gen_seek: %d %s\n",
           b->stream, av_ts2str((int64_t)target));
    return true;
}

bool ff_vive_sb_cached(uint64_t job, uint64_t upper, uint64_t position, uint64_t stamp,
                       uint64_t limit, uint64_t target)
{
    AVFormatContext *s = sb_job(job)->s;
    if (upper) {
        av_assert1((int64_t)stamp >= (int64_t)target);
        av_log(s, AV_LOG_TRACE, "using cached pos_max=0x%"PRIx64" pos_limit=0x%"PRIx64" dts_max=%s\n",
               position, limit, av_ts2str((int64_t)stamp));
    } else {
        av_log(s, AV_LOG_TRACE, "using cached pos_min=0x%"PRIx64" dts_min=%s\n",
               position, av_ts2str((int64_t)stamp));
    }
    return true;
}

bool ff_vive_sb_unused_low(uint64_t index)
{
    av_assert1(index == 0);
    return true;
}

bool ff_vive_sb_forward(uint64_t previous, uint64_t actual)
{
    av_assert0((int64_t)actual > (int64_t)previous);
    return true;
}

bool ff_vive_sb_window(uint64_t job, uint64_t low, uint64_t high, uint64_t earliest, uint64_t latest,
                       uint64_t limit)
{
    av_log(sb_job(job)->s, AV_LOG_TRACE,
           "pos_min=0x%"PRIx64" pos_max=0x%"PRIx64" dts_min=%s dts_max=%s\n",
           low, high, av_ts2str((int64_t)earliest), av_ts2str((int64_t)latest));
    av_assert0((int64_t)limit <= (int64_t)high);
    return true;
}

bool ff_vive_sb_observe(uint64_t job, uint64_t low, uint64_t actual, uint64_t high,
                        uint64_t earliest, uint64_t stamp, uint64_t latest, uint64_t target,
                        uint64_t limit, uint64_t start, uint64_t stalled)
{
    av_log(sb_job(job)->s, AV_LOG_TRACE, "%"PRId64" %"PRId64" %"PRId64" / %s %s %s"
           " target:%s limit:%"PRId64" start:%"PRId64" noc:%d\n",
           (int64_t)low, (int64_t)actual, (int64_t)high, av_ts2str((int64_t)earliest),
           av_ts2str((int64_t)stamp), av_ts2str((int64_t)latest), av_ts2str((int64_t)target),
           (int64_t)limit, (int64_t)start, (int)stalled);
    return true;
}

bool ff_vive_sb_missing(uint64_t job)
{
    av_log(sb_job(job)->s, AV_LOG_ERROR, "read_timestamp() failed in the middle\n");
    return true;
}

int ff_seek_frame_binary(AVFormatContext *s, int stream_index, int64_t target_ts, int flags)
{
    SeekBinary b = { .s = s, .stream = stream_index, .format = ffifmt(s->iformat) };
    uint64_t status;
    return vive_seek_binary_frame((uintptr_t)&b, stream_index, target_ts, flags, &status) ? (int)status : -1;
}

int ff_find_last_ts(AVFormatContext *s, int stream_index, int64_t *ts, int64_t *pos,
                    SeekTimestampReader read_timestamp_func)
{
    SeekBinary b = { .s = s, .stream = stream_index, .read = read_timestamp_func };
    uint64_t stamp, where;
    if (!vive_seek_binary_last((uintptr_t)&b, stream_index, &stamp, &where))
        return -1;
    if (ts)
        *ts = (int64_t)stamp;
    if (pos)
        *pos = (int64_t)where;
    return 0;
}

int64_t ff_gen_search(AVFormatContext *s, int stream_index, int64_t target_ts,
                      int64_t pos_min, int64_t pos_max, int64_t pos_limit,
                      int64_t ts_min, int64_t ts_max, int flags, int64_t *ts_ret,
                      SeekTimestampReader read_timestamp_func)
{
    SeekBinary b = { .s = s, .stream = stream_index, .read = read_timestamp_func };
    uint64_t where, stamp;
    if (!vive_seek_binary_search((uintptr_t)&b, stream_index, target_ts, pos_min, pos_max, pos_limit,
                                 ts_min, ts_max, flags, &where, &stamp))
        return -1;
    *ts_ret = (int64_t)stamp;
    return (int64_t)where;
}
