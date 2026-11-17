/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DOVI_TS_ADAPTER_H
#define VIVE_DOVI_TS_ADAPTER_H
#include <vive_dovi_ts.h>
#define DOVI_SERVICE(name) ff_vive_dvts_##name
#include "record_projection.h"
#undef DOVI_SERVICE

bool ff_vive_dvts_trace(uint64_t job, uint64_t dependency);
bool ff_vive_dvts_trace(uint64_t job, uint64_t dependency)
{
    const ViveDOVIRecord *r = (const ViveDOVIRecord *)(uintptr_t)job;
    const AVDOVIDecoderConfigurationRecord *d = r->record;
    av_log(r->logctx, AV_LOG_TRACE, "DOVI, version: %d.%d, profile: %d, level: %d, "
           "rpu flag: %d, el flag: %d, bl flag: %d, dependency_pid: %d, "
           "compatibility id: %d, compression: %d\n", d->dv_version_major, d->dv_version_minor,
           d->dv_profile, d->dv_level, d->rpu_present_flag, d->el_present_flag, d->bl_present_flag,
           (int)(int32_t)dependency, d->dv_bl_signal_compatibility_id, d->dv_md_compression);
    return true;
}

static int vive_dovi_transport(AVFormatContext *fc, AVStream *s, const uint8_t **cursor, const uint8_t *end)
{
    ViveDOVIRecord job = {.logctx = fc, .stream = s};
    uint64_t status, used;
    if (!vive_dovi_ts_descriptor(*cursor, end - *cursor, (uintptr_t)&job, &status, &used))
        return AVERROR_INVALIDDATA;
    *cursor += used;
    return (int32_t)status;
}
#endif
