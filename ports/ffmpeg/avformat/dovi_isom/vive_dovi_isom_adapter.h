/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DOVI_ISOM_ADAPTER_H
#define VIVE_DOVI_ISOM_ADAPTER_H
#include <vive_dovi_isom.h>
#include "libavutil/avassert.h"
#include "libavutil/intreadwrite.h"

#define DOVI_SERVICE(name) ff_vive_disom_##name
#include "record_projection.h"
#undef DOVI_SERVICE

bool ff_vive_disom_trace(uint64_t job);
bool ff_vive_disom_trace(uint64_t job)
{
    ViveDOVIRecord *r = (ViveDOVIRecord *)(uintptr_t)job;
    const AVDOVIDecoderConfigurationRecord *d = r->record;
    av_log(r->logctx, AV_LOG_TRACE,
           "DOVI in dvcC/dvvC/dvwC box, version: %d.%d, profile: %d, level: %d, "
           "rpu flag: %d, el flag: %d, bl flag: %d, compatibility id: %d, compression: %d\n",
           d->dv_version_major, d->dv_version_minor, d->dv_profile, d->dv_level, d->rpu_present_flag,
           d->el_present_flag, d->bl_present_flag, d->dv_bl_signal_compatibility_id, d->dv_md_compression);
    return true;
}

uint32_t ff_isom_dovi_tag(unsigned profile, int matroska)
{
    uint64_t tag;
    av_assert0(vive_dovi_isom_tag(profile, matroska, &tag));
    return tag;
}

int ff_isom_parse_dvcc_dvvc(void *logctx, AVStream *st, const uint8_t *data, uint64_t size)
{
    ViveDOVIRecord job = { .logctx = logctx, .stream = st };
    uint64_t status;
    /* Only the five defined configuration bytes need to be borrowed. */
    if (!vive_dovi_isom_read(data, FFMIN(size, 5), size, (uintptr_t)&job, &status))
        return AVERROR_INVALIDDATA;
    return (int32_t)status;
}

void ff_isom_put_dvcc_dvvc(void *logctx, uint8_t out[ISOM_DVCC_DVVC_SIZE],
                           const AVDOVIDecoderConfigurationRecord *d)
{
    uint64_t tag;
    char name[5] = {0};
    av_assert0(vive_dovi_isom_write(out, ISOM_DVCC_DVVC_SIZE,
                                    d->dv_version_major, d->dv_version_minor, d->dv_profile,
                                    d->dv_level, d->rpu_present_flag, d->el_present_flag,
                                    d->bl_present_flag, d->dv_bl_signal_compatibility_id,
                                    d->dv_md_compression, &tag));
    AV_WB32(name, tag);
    av_log(logctx, AV_LOG_DEBUG, "DOVI in %s box, version: %d.%d, profile: %d, level: %d, "
           "rpu flag: %d, el flag: %d, bl flag: %d, compatibility id: %d, compression: %d\n",
           name, d->dv_version_major, d->dv_version_minor, d->dv_profile, d->dv_level,
           d->rpu_present_flag, d->el_present_flag, d->bl_present_flag,
           d->dv_bl_signal_compatibility_id, d->dv_md_compression);
}
#endif
