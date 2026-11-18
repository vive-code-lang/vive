/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "clock_abi.h"

static void force_codec_ids(AVFormatContext *, AVStream *);

bool ff_vive_dc_state(uint64_t stream, uint64_t *bits, uint64_t *reference, uint64_t *behavior)
{
    const AVStream *st = (const AVStream *)(uintptr_t)stream;
    const FFStream *sti = cffstream(st);
    *bits = st->pts_wrap_bits;
    *reference = sti->pts_wrap_reference;
    *behavior = sti->pts_wrap_behavior;
    return true;
}

bool ff_vive_dc_set(uint64_t stream, uint64_t reference, uint64_t behavior)
{
    FFStream *sti = ffstream((AVStream *)(uintptr_t)stream);
    sti->pts_wrap_reference = reference;
    sti->pts_wrap_behavior = behavior;
    return true;
}

bool ff_vive_dc_stream(uint64_t context, uint64_t index, uint64_t *stream)
{
    *stream = (uintptr_t)((AVFormatContext *)(uintptr_t)context)->streams[index];
    return true;
}

bool ff_vive_dc_count(uint64_t context, uint64_t *count)
{
    *count = ((AVFormatContext *)(uintptr_t)context)->nb_streams;
    return true;
}

bool ff_vive_dc_default(uint64_t context, uint64_t *index)
{
    *index = av_find_default_stream_index((AVFormatContext *)(uintptr_t)context);
    return true;
}

bool ff_vive_dc_next_program(uint64_t context, uint64_t previous, uint64_t index, uint64_t *program)
{
    *program = (uintptr_t)av_find_program_from_stream((AVFormatContext *)(uintptr_t)context,
                                                     (AVProgram *)(uintptr_t)previous, index);
    return true;
}

bool ff_vive_dc_program(uint64_t program, uint64_t *reference, uint64_t *behavior, uint64_t *size)
{
    const AVProgram *p = (const AVProgram *)(uintptr_t)program;
    *reference = p->pts_wrap_reference;
    *behavior = p->pts_wrap_behavior;
    *size = p->nb_stream_indexes;
    return true;
}

bool ff_vive_dc_member(uint64_t program, uint64_t index, uint64_t *member)
{
    *member = ((const AVProgram *)(uintptr_t)program)->stream_index[index];
    return true;
}

bool ff_vive_dc_set_program(uint64_t program, uint64_t reference, uint64_t behavior)
{
    AVProgram *p = (AVProgram *)(uintptr_t)program;
    p->pts_wrap_reference = reference;
    p->pts_wrap_behavior = behavior;
    return true;
}

bool ff_vive_dc_format(uint64_t context, uint64_t *correct)
{
    *correct = ((AVFormatContext *)(uintptr_t)context)->correct_ts_overflow;
    return true;
}

bool ff_vive_dc_timebase(uint64_t stream, uint64_t *num, uint64_t *den)
{
    AVRational base = ((AVStream *)(uintptr_t)stream)->time_base;
    *num = base.num;
    *den = base.den;
    return true;
}

bool ff_vive_dc_history(uint64_t stream, uint64_t *first, uint64_t *start, uint64_t *current)
{
    AVStream *st = (AVStream *)(uintptr_t)stream;
    *first = ffstream(st)->first_dts;
    *start = st->start_time;
    *current = ffstream(st)->cur_dts;
    return true;
}

bool ff_vive_dc_history_set(uint64_t stream, uint64_t first, uint64_t start, uint64_t current)
{
    AVStream *st = (AVStream *)(uintptr_t)stream;
    ffstream(st)->first_dts = first;
    st->start_time = start;
    ffstream(st)->cur_dts = current;
    return true;
}

bool ff_vive_dc_stamps(uint64_t packet, uint64_t *index, uint64_t *dts, uint64_t *pts)
{
    const AVPacket *pkt = (const AVPacket *)(uintptr_t)packet;
    *index = pkt->stream_index;
    *dts = pkt->dts;
    *pts = pkt->pts;
    return true;
}

bool ff_vive_dc_stamps_set(uint64_t packet, uint64_t dts, uint64_t pts)
{
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    pkt->dts = dts;
    pkt->pts = pts;
    return true;
}

bool ff_vive_dc_force(uint64_t context, uint64_t stream)
{
    force_codec_ids((AVFormatContext *)(uintptr_t)context, (AVStream *)(uintptr_t)stream);
    return true;
}

bool ff_vive_dc_wallclock(uint64_t context, uint64_t *enabled)
{
    *enabled = ((AVFormatContext *)(uintptr_t)context)->use_wallclock_as_timestamps;
    return true;
}

bool ff_vive_dc_now(uint64_t *usec)
{
    *usec = av_gettime();
    return true;
}

int64_t ff_wrap_timestamp(const AVStream *st, int64_t stamp)
{
    const FFStream *sti = cffstream(st);
    uint64_t result;
    bool ok = vive_demux_clock_wrap(st->pts_wrap_bits, sti->pts_wrap_reference,
                                    sti->pts_wrap_behavior, stamp, &result);
    av_assert0(ok);
    return (int64_t)result;
}
