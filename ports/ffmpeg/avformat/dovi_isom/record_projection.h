/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DOVI_RECORD_PROJECTION_H
#define VIVE_DOVI_RECORD_PROJECTION_H
typedef struct ViveDOVIRecord {
    void *logctx;
    AVStream *stream;
    AVDOVIDecoderConfigurationRecord *record;
    size_t size;
} ViveDOVIRecord;

#define DOVI_LEAF(name, ...) bool DOVI_SERVICE(name)(__VA_ARGS__); bool DOVI_SERVICE(name)(__VA_ARGS__)
#define JOB ((ViveDOVIRecord *)(uintptr_t)job)
DOVI_LEAF(allocate, uint64_t job, uint64_t *present)
{
    JOB->record = av_dovi_alloc(&JOB->size);
    *present = !!JOB->record;
    return true;
}
DOVI_LEAF(fields, uint64_t job, uint64_t major, uint64_t minor, uint64_t profile, uint64_t level,
      uint64_t rpu, uint64_t el, uint64_t bl, uint64_t compatibility, uint64_t compression)
{
    AVDOVIDecoderConfigurationRecord *record = JOB->record;
    record->dv_version_major = major;
    record->dv_version_minor = minor;
    record->dv_profile = profile;
    record->dv_level = level;
    record->rpu_present_flag = rpu;
    record->el_present_flag = el;
    record->bl_present_flag = bl;
    record->dv_bl_signal_compatibility_id = compatibility;
    record->dv_md_compression = compression;
    return true;
}
DOVI_LEAF(attach, uint64_t job, uint64_t *attached)
{
    AVCodecParameters *par = JOB->stream->codecpar;
    *attached = !!av_packet_side_data_add(&par->coded_side_data, &par->nb_coded_side_data,
                                         AV_PKT_DATA_DOVI_CONF, (uint8_t *)JOB->record, JOB->size, 0);
    return true;
}
DOVI_LEAF(release, uint64_t job)
{
    av_free(JOB->record);
    return true;
}
#undef JOB
#undef DOVI_LEAF
#endif
