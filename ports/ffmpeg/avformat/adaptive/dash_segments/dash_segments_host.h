/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include "vive_dash_segments.h"

static void write_hls_media_playlist(OutputStream *os, AVFormatContext *s,
                                     int representation_id, int final, char *prefetch_url);

bool ff_vive_dso_put(uint64_t io, const uint8_t *data, size_t len)
{
    avio_write((AVIOContext *)(uintptr_t)io, data, len);
    return true;
}
bool ff_vive_dso_number(uint64_t io, uint64_t n)
{
    avio_printf((AVIOContext *)(uintptr_t)io, "%"PRId64, (int64_t)n);
    return true;
}
bool ff_vive_dso_real3(uint64_t io, uint64_t bits)
{
    avio_printf((AVIOContext *)(uintptr_t)io, "%.3f", av_int2double(bits));
    return true;
}
bool ff_vive_dso_string(uint64_t io, uint64_t ptr)
{
    avio_printf((AVIOContext *)(uintptr_t)io, "%s", (const char *)(uintptr_t)ptr);
    return true;
}
bool ff_vive_dso_clock(uint64_t os, uint64_t i, uint64_t *time, uint64_t *duration)
{
    const Segment *seg = ((OutputStream *)(uintptr_t)os)->segments[i];
    *time = seg->time;
    *duration = seg->duration;
    return true;
}
bool ff_vive_dso_extent(uint64_t os, uint64_t i, uint64_t *start,
                        uint64_t *length, uint64_t *index_length, uint64_t *file)
{
    const Segment *seg = ((OutputStream *)(uintptr_t)os)->segments[i];
    *start = seg->start_pos;
    *length = seg->range_length;
    *index_length = seg->index_length;
    *file = (uintptr_t)seg->file;
    return true;
}
bool ff_vive_dso_hls(uint64_t os, uint64_t ctx, uint64_t rep, uint64_t final)
{
    write_hls_media_playlist((OutputStream *)(uintptr_t)os, (AVFormatContext *)(uintptr_t)ctx, rep, final, NULL);
    return true;
}

static void get_start_index_number(OutputStream *os, DASHContext *c, int *index, int *number)
{
    uint64_t first, seq;
    av_assert0(vive_dash_segments_window(os->nb_segments, os->segment_index, c->window_size, &first, &seq));
    *index = first;
    *number = seq;
}

static void output_segment_list(OutputStream *os, AVIOContext *out, AVFormatContext *s,
                                int representation_id, int final)
{
    DASHContext *c = s->priv_data;
    int first, seq;
    get_start_index_number(os, c, &first, &seq);
    av_assert0(vive_dash_segments_output((uintptr_t)os, (uintptr_t)out, (uintptr_t)s,
               representation_id, final, first, seq, os->nb_segments, c->use_template, c->use_timeline,
               os->ctx->streams[0]->time_base.den, c->streaming, av_double2int(os->availability_time_offset),
               c->presentation_time_offset, os->seg_duration, os->last_duration, c->single_file,
               (uintptr_t)os->init_seg_name, (uintptr_t)os->media_seg_name, (uintptr_t)os->initfile,
               os->init_start_pos, os->init_range_length, c->lhls));
}

static void write_time(AVIOContext *out, int64_t microseconds)
{
    av_assert0(vive_dash_segments_time((uintptr_t)out, microseconds));
}
