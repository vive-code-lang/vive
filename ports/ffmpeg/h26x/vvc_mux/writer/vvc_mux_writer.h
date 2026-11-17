/* SPDX-License-Identifier: LGPL-2.1-or-later */

#include "vive_vvc_mux_writer.h"

typedef struct FFViveVVCWriter {
    AVIOContext *pb;
    VVCDecoderConfigurationRecord *record;
    uint8_t packed[64];
} FFViveVVCWriter;

static FFViveVVCWriter *vvc_writer(uint64_t job)
{
    return (FFViveVVCWriter *)(uintptr_t)job;
}

bool ff_vive_vvcw_set_rates(uint64_t job, uint64_t average, uint64_t constant)
{
    VVCDecoderConfigurationRecord *r = vvc_writer(job)->record;
    r->avg_frame_rate = average;
    r->constant_frame_rate = constant;
    return true;
}

bool ff_vive_vvcw_picture(uint64_t job, uint64_t *length_size, uint64_t *present, uint64_t *ols,
                          uint64_t *layers, uint64_t *chroma, uint64_t *depth, uint64_t *width,
                          uint64_t *height, uint64_t *arrays)
{
    const VVCDecoderConfigurationRecord *r = vvc_writer(job)->record;
    *length_size = r->lengthSizeMinusOne;
    *present = r->ptl_present_flag;
    *ols = r->ols_idx;
    *layers = r->num_sublayers;
    *chroma = r->chroma_format_idc;
    *depth = r->bit_depth_minus8;
    *width = r->max_picture_width;
    *height = r->max_picture_height;
    *arrays = r->num_of_arrays;
    return true;
}

bool ff_vive_vvcw_ptl(uint64_t job, uint64_t *count, uint64_t *profile, uint64_t *tier, uint64_t
                      *level, uint64_t *frame, uint64_t *multi, uint64_t *profiles)
{
    const VVCPTLRecord *p = &vvc_writer(job)->record->ptl;
    *count = p->num_bytes_constraint_info;
    *profile = p->general_profile_idc;
    *tier = p->general_tier_flag;
    *level = p->general_level_idc;
    *frame = p->ptl_frame_only_constraint_flag;
    *multi = p->ptl_multilayer_enabled_flag;
    *profiles = p->ptl_num_sub_profiles;
    return true;
}

bool ff_vive_vvcw_constraint(uint64_t job, uint64_t i, uint64_t *value)
{
    *value = vvc_writer(job)->record->ptl.general_constraint_info[i];
    return true;
}

bool ff_vive_vvcw_sublayer(uint64_t job, uint64_t i, uint64_t *present, uint64_t *level)
{
    const VVCPTLRecord *p = &vvc_writer(job)->record->ptl;
    *present = p->ptl_sublayer_level_present_flag[i];
    *level = p->sublayer_level_idc[i];
    return true;
}

bool ff_vive_vvcw_subprofile(uint64_t job, uint64_t i, uint64_t *profile)
{
    *profile = vvc_writer(job)->record->ptl.general_sub_profile_idc[i];
    return true;
}

bool ff_vive_vvcw_array(uint64_t job, uint64_t i, uint64_t *count, uint64_t *type, uint64_t
                        *complete)
{
    const VVCCNALUnitArray *a = &vvc_writer(job)->record->arrays[i];
    *count = a->num_nalus;
    *type = a->NAL_unit_type;
    *complete = a->array_completeness;
    return true;
}

bool ff_vive_vvcw_length(uint64_t job, uint64_t i, uint64_t j, uint64_t *size)
{
    *size = vvc_writer(job)->record->arrays[i].nal_unit_length[j];
    return true;
}

bool ff_vive_vvcw_u8(uint64_t job, uint64_t value)
{
    avio_w8(vvc_writer(job)->pb, value);
    return true;
}

bool ff_vive_vvcw_be16(uint64_t job, uint64_t value)
{
    avio_wb16(vvc_writer(job)->pb, value);
    return true;
}

bool ff_vive_vvcw_be32(uint64_t job, uint64_t value)
{
    avio_wb32(vvc_writer(job)->pb, value);
    return true;
}

bool ff_vive_vvcw_packed(uint64_t job, uint64_t size)
{
    FFViveVVCWriter *w = vvc_writer(job);
    avio_write(w->pb, w->packed, size);
    return true;
}

bool ff_vive_vvcw_unit(uint64_t job, uint64_t i, uint64_t j, uint64_t size)
{
    FFViveVVCWriter *w = vvc_writer(job);
    avio_write(w->pb, w->record->arrays[i].nal_unit[j], size);
    return true;
}

bool ff_vive_vvcw_invalid(uint64_t *error)
{
    *error = (uint32_t)AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_vvcw_missing(uint64_t job)
{
    const VVCDecoderConfigurationRecord *vvcc = vvc_writer(job)->record;
    av_assert0(vvcc->ptl.num_bytes_constraint_info);
    return true;
}

bool ff_vive_vvcw_trace(uint64_t tag, uint64_t value)
{
    static const char *const format[] = {
        "lengthSizeMinusOne:                  %u\n",
        "ptl_present_flag:                    %u\n",
        "ols_idx:                             %u\n",
        "num_sublayers:                       %u\n",
        "constant_frame_rate:                 %u\n",
        "chroma_format_idc:                   %u\n",
        "bit_depth_minus8:                    %u\n",
        "num_bytes_constraint_info:           %u\n",
        "general_profile_idc:                 %u\n",
        "general_tier_flag:                   %u\n",
        "general_level_idc:                   %u\n",
        "ptl_frame_only_constraint_flag:      %u\n",
        "ptl_multilayer_enabled_flag:         %u\n",
        "num_sub_profiles:                    %u\n",
        "max_picture_width:                   %u\n",
        "max_picture_height:                  %u\n",
        "avg_frame_rate:                      %u\n",
        "num_of_arrays:                       %u\n",
    };
    av_log(NULL, AV_LOG_TRACE, format[tag], (unsigned)value);
    return true;
}

bool ff_vive_vvcw_trace_at(uint64_t tag, uint64_t i, uint64_t value)
{
    static const char *const format[] = {
        "general_constraint_info[%u]:          %u\n",
        "ptl_sublayer_level_present_flag[%u]:  %u\n",
        "sublayer_level_idc[%u]: %u\n",
        "general_sub_profile_idc[%u]:         %x\n",
        "array_completeness[%u]:               %u\n",
        "NAL_unit_type[%u]:                    %u\n",
        "num_nalus[%u]:                        %u\n",
    };
    av_log(NULL, AV_LOG_TRACE, format[tag], (unsigned)i, (unsigned)value);
    return true;
}

bool ff_vive_vvcw_trace_length(uint64_t i, uint64_t j, uint64_t value)
{
    av_log(NULL, AV_LOG_TRACE, "nal_unit_length[%u][%u]:               %u\n",
           (unsigned)i, (unsigned)j, (unsigned)value);
    return true;
}

static int vive_vvcc_write(AVIOContext *pb, VVCDecoderConfigurationRecord *record)
{
    FFViveVVCWriter job = { .pb = pb, .record = record };
    uint64_t status;
    return vive_mux_vvc_write(job.packed, sizeof(job.packed), (uintptr_t)&job, &status)
           ? (int32_t)status : AVERROR_BUG;
}
