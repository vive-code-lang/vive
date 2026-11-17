/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#ifndef VIVE_FFPLAY_FILTER_PUMP_H
#define VIVE_FFPLAY_FILTER_PUMP_H
#include "vive_ffplay_playback.h"
#include "libavutil/intfloat.h"

typedef struct FFplayFilterPump {
    VideoState *state;
    Decoder *decoder;
    AVFilterContext *source, *sink;
    AVFrame *frame;
    int *status;
} FFplayFilterPump;

bool vive_ffplay_pump_source(uint64_t handle, uint64_t *status)
{
    FFplayFilterPump *pump = (FFplayFilterPump *)(uintptr_t)handle;
    *pump->status = av_buffersrc_add_frame(pump->source, pump->frame);
    *status = *pump->status;
    return true;
}

bool vive_ffplay_pump_sink(uint64_t handle, uint64_t *status)
{
    FFplayFilterPump *pump = (FFplayFilterPump *)(uintptr_t)handle;
    *pump->status = av_buffersink_get_frame_flags(pump->sink, pump->frame, 0);
    *status = *pump->status;
    return true;
}

bool vive_ffplay_pump_ticks(uint64_t *micros)
{
    *micros = av_gettime_relative();
    return true;
}

bool vive_ffplay_pump_start_clock(uint64_t handle, uint64_t seconds)
{
    FFplayFilterPump *pump = (FFplayFilterPump *)(uintptr_t)handle;
    pump->state->frame_last_returned_time = av_int2double(seconds);
    return true;
}

bool vive_ffplay_pump_finish_serial(uint64_t handle)
{
    FFplayFilterPump *pump = (FFplayFilterPump *)(uintptr_t)handle;
    pump->decoder->finished = pump->decoder->pkt_serial;
    return true;
}

bool vive_ffplay_pump_clear_status(uint64_t handle)
{
    FFplayFilterPump *pump = (FFplayFilterPump *)(uintptr_t)handle;
    *pump->status = 0;
    return true;
}

bool vive_ffplay_pump_previous_clock(uint64_t handle, uint64_t *bits)
{
    FFplayFilterPump *pump = (FFplayFilterPump *)(uintptr_t)handle;
    *bits = av_double2int(pump->state->frame_last_returned_time);
    return true;
}

bool vive_ffplay_pump_write_delay(uint64_t handle, uint64_t seconds)
{
    FFplayFilterPump *pump = (FFplayFilterPump *)(uintptr_t)handle;
    pump->state->frame_last_filter_delay = av_int2double(seconds);
    return true;
}
#endif
