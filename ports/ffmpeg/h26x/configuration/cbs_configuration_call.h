/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VIVE_CBS_CONFIGURATION_CALL_H
#define FF_VIVE_CBS_CONFIGURATION_CALL_H
#include <vive_h26x_configuration.h>
#include "libavcodec/cbs_h2645.h"
#include "libavcodec/cbs_internal.h"
#include "libavutil/avassert.h"

typedef struct FFViveNALConfig {
    CodedBitstreamContext *ctx;
    CodedBitstreamFragment *frag;
    CodedBitstreamH2645Context *common;
    unsigned codec;
} FFViveNALConfig;

static inline int ff_vive_cbs_configuration(CodedBitstreamContext *ctx, CodedBitstreamFragment *frag,
                                            CodedBitstreamH2645Context *common, int header, unsigned codec)
{
    FFViveNALConfig j = { ctx, frag, common, codec };
    uint64_t kind, status;
    av_assert0(frag->data && frag->nb_units == 0);
    if (!vive_cbs_cfg_record(frag->data, frag->data_size, header, codec, &kind) ||
        !vive_cbs_cfg_split(frag->data, frag->data_size, (uintptr_t)&j, kind, !!common->mp4,
                            common->nal_length_size, AVERROR_INVALIDDATA, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
#endif
