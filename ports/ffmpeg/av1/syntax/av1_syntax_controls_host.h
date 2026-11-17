/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_SYNTAX_CONTROLS_HOST_H
#define VIVE_AV1_SYNTAX_CONTROLS_HOST_H
#include "av1_syntax_controls_api.h"
#include "av1_syntax_tiles_host.h"

bool AV1_CONTROL_FILTER_CONTEXT(uint64_t job, uint64_t *lossless, uint64_t *planes)
{
    const CodedBitstreamAV1Context *p = av1_tiles_context(job);
    *lossless = p->coded_lossless;
    *planes = p->num_planes;
    return true;
}
bool AV1_CONTROL_SEGMENT_REF(uint64_t job, uint64_t slot, uint64_t segment,
                             uint64_t feature, uint64_t *enabled, uint64_t *value)
{
    const AV1ReferenceFrameState *ref = &av1_tiles_context(job)->ref[slot];
    *enabled = ref->feature_enabled[segment][feature];
    *value = ref->feature_value[segment][feature];
    return true;
}
bool AV1_CONTROL_DELTA_REF(uint64_t job, uint64_t slot, uint64_t mode, uint64_t i, uint64_t *value)
{
    const AV1ReferenceFrameState *ref = &av1_tiles_context(job)->ref[slot];
    *value = mode ? ref->loop_filter_mode_deltas[i] : ref->loop_filter_ref_deltas[i];
    return true;
}
#endif
