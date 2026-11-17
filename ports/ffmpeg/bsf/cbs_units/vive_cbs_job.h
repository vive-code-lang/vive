/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CBS_JOB_H
#define VIVE_CBS_JOB_H
#include <vive_cbs_units.h>
#include "libavcodec/bsf.h"
#include "libavcodec/bsf_internal.h"
#include "libavcodec/cbs.h"

typedef struct ViveCBSJob {
    AVBSFContext *bsf;
    AVPacket *packet;
    CodedBitstreamContext **input, **output;
    CodedBitstreamFragment *fragment;
    int error;
} ViveCBSJob;

ViveCBSJob ff_vive_cbs_begin(AVBSFContext *bsf, AVPacket *packet,
                             CodedBitstreamContext **input, CodedBitstreamContext **output,
                             CodedBitstreamFragment *fragment);

static inline ViveCBSJob *vive_cbs_job(uint64_t ref)
{
    return (ViveCBSJob *)(uintptr_t)ref;
}

static inline bool vive_cbs_status(ViveCBSJob *job, int ret)
{
    if (ret < 0)
        job->error = ret;
    return ret >= 0;
}
#endif
