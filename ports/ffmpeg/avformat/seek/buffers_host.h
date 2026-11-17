/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "buffers_abi.h"

static AVFormatContext *seek_buffer_format(uint64_t job)
{
    return (AVFormatContext *)(uintptr_t)job;
}

bool ff_vive_seek_stream(uint64_t job, uint64_t ordinal, uint64_t *stream, uint64_t *view,
                         uint64_t *count, uint64_t *num, uint64_t *den)
{
    AVStream *st = seek_buffer_format(job)->streams[ordinal];
    const FFStream *si = cffstream(st);
    *stream = (uintptr_t)st;
    *view = (uintptr_t)si->index_entries;
    *count = si->nb_index_entries;
    *num = st->time_base.num;
    *den = st->time_base.den;
    return true;
}

bool ff_vive_seek_base(uint64_t stream, uint64_t *num, uint64_t *den)
{
    const AVStream *st = (AVStream *)(uintptr_t)stream;
    *num = st->time_base.num;
    *den = st->time_base.den;
    return true;
}

bool ff_vive_seek_set_dts(uint64_t stream, uint64_t value)
{
    ffstream((AVStream *)(uintptr_t)stream)->cur_dts = value;
    return true;
}

bool ff_vive_seek_buffer_entry(uint64_t view, uint64_t ordinal, uint64_t *pos, uint64_t *pts, uint64_t *size)
{
    const AVIndexEntry *e = (const AVIndexEntry *)(uintptr_t)view + ordinal;
    *pos = e->pos;
    *pts = e->timestamp;
    *size = e->size;
    return true;
}

bool ff_vive_seek_sizes(uint64_t job, uint64_t *buffer, uint64_t *threshold)
{
    AVIOContext *io = seek_buffer_format(job)->pb;
    *buffer = io->buffer_size;
    *threshold = ffiocontext(io)->short_seek_threshold;
    return true;
}

bool ff_vive_seek_resize(uint64_t job, uint64_t size, uint64_t *result)
{
    *result = ffio_realloc_buf(seek_buffer_format(job)->pb, size);
    return true;
}

bool ff_vive_seek_threshold(uint64_t job, uint64_t threshold)
{
    ffiocontext(seek_buffer_format(job)->pb)->short_seek_threshold = threshold;
    return true;
}

bool ff_vive_seek_buffer_log(uint64_t job, uint64_t reason, uint64_t size)
{
    AVFormatContext *s = seek_buffer_format(job);
    switch (reason) {
    case 0: av_log(s, AV_LOG_INFO,
                   "Protocol name not provided, cannot determine if input is local or "
                   "a network protocol, buffers and access patterns cannot be configured "
                   "optimally without knowing the protocol\n"); break;
    case 1: av_log(s, AV_LOG_VERBOSE, "Reconfiguring buffers to size %"PRId64"\n", (int64_t)size); break;
    case 2: av_log(s, AV_LOG_ERROR, "Realloc buffer fail.\n"); break;
    }
    return true;
}

void avpriv_update_cur_dts(AVFormatContext *s, AVStream *ref_st, int64_t timestamp)
{
    vive_seek_index_clocks((uintptr_t)s, s->nb_streams, (uintptr_t)ref_st, timestamp);
}

void ff_configure_buffers_for_index(AVFormatContext *s, int64_t time_tolerance)
{
    const char *protocol = avio_find_protocol_name(s->url);
    av_assert0(time_tolerance >= 0);
    vive_seek_index_buffers((uintptr_t)s, (const uint8_t *)protocol, protocol ? strlen(protocol) : 0,
                            protocol != NULL, s->nb_streams, time_tolerance);
}
