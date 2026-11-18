/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MASK_FRAMES_H
#define VIVE_MASK_FRAMES_H
#include "libavutil/avassert.h"
#include "libavutil/imgutils.h"
#include "libavutil/pixdesc.h"
#include "libavfilter/video.h"
#include "libavfilter/framesync.h"
#include <vive_video_masks.h>
#include <stdatomic.h>

/* Each submitter retains its real context type; this transient descriptor
 * exists only for one synchronized output and its joined slice jobs. */
struct ViveMaskSpec { int kind, inputs, planes, depth, mask, option, limit; };
typedef struct ViveMaskEvent {
    FFFrameSync *sync;
    int (*process)(FFFrameSync *);
    const struct ViveMaskSpec *spec;
    AVFilterLink *link;
    AVFrame *frames[4], *out;
    const AVPixFmtDescriptor *format;
    atomic_int failed;
} ViveMaskEvent;

int ff_vive_mask_config(AVFilterLink *, FFFrameSync *, int (*)(FFFrameSync *), int, int);
int ff_vive_mask_event(FFFrameSync *, const struct ViveMaskSpec *);

#endif
