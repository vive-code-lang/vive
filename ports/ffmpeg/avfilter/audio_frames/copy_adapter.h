/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "audio_frames.h"

static int filter_frame(AVFilterLink *in, AVFrame *frame)
{
    uint64_t ret;
    return ff_vive_audio_result(vive_af_copy_frame((uintptr_t)in->dst, (uintptr_t)frame, frame->nb_samples,
                              AVERROR(ENOMEM), &ret), &ret);
}
