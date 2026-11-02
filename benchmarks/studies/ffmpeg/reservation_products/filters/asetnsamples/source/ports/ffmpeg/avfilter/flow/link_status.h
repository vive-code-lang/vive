/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_LINK_STATUS_H
#define VIVE_FFMPEG_LINK_STATUS_H
#include <stdbool.h>
#include <stdint.h>

#ifdef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
static inline bool ff_vive_link_output_closed(uint64_t output, uint64_t *status)
{
    int value = ff_outlink_get_status((AVFilterLink *)(uintptr_t)output);
    if (!value)
        return false;
    *status = (int64_t)value;
    return true;
}

static inline bool ff_vive_link_close_input(uint64_t input, uint64_t status)
{
    ff_inlink_set_status((AVFilterLink *)(uintptr_t)input, (int)status);
    return true;
}

static inline bool ff_vive_link_acknowledge(uint64_t input, uint64_t *status, uint64_t *pts)
{
    int code;
    int64_t time;
    if (!ff_inlink_acknowledge_status((AVFilterLink *)(uintptr_t)input, &code, &time))
        return false;
    *status = (int64_t)code;
    *pts = time;
    return true;
}

static inline bool ff_vive_link_close_output(uint64_t output, uint64_t status, uint64_t pts)
{
    ff_outlink_set_status((AVFilterLink *)(uintptr_t)output, (int)status, (int64_t)pts);
    return true;
}

static inline bool ff_vive_link_wants_frame(uint64_t output)
{
    return ff_outlink_frame_wanted((AVFilterLink *)(uintptr_t)output);
}

static inline bool ff_vive_link_request_frame(uint64_t input)
{
    ff_inlink_request_frame((AVFilterLink *)(uintptr_t)input);
    return true;
}
#else
bool ff_vive_link_output_closed(uint64_t, uint64_t *);
bool ff_vive_link_close_input(uint64_t, uint64_t);
bool ff_vive_link_acknowledge(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_link_close_output(uint64_t, uint64_t, uint64_t);
bool ff_vive_link_wants_frame(uint64_t);
bool ff_vive_link_request_frame(uint64_t);
#endif
#endif
