/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vvc_mux_parameters.h>
#include <h26x_bit_context.h>

static inline VVCDecoderConfigurationRecord *vmux_parameters(uint64_t job)
{
    return (VVCDecoderConfigurationRecord *)(uintptr_t)job;
}

bool ff_vive_vmux_ps_header(uint64_t job, uint64_t *layers, uint64_t *profile, uint64_t *tier,
                            uint64_t *level, uint64_t *frame, uint64_t *multi, uint64_t *profiles)
{
    const VVCDecoderConfigurationRecord *r = vmux_parameters(job);
    *layers = r->num_sublayers;
    *profile = r->ptl.general_profile_idc;
    *tier = r->ptl.general_tier_flag;
    *level = r->ptl.general_level_idc;
    *frame = r->ptl.ptl_frame_only_constraint_flag;
    *multi = r->ptl.ptl_multilayer_enabled_flag;
    *profiles = r->ptl.ptl_num_sub_profiles;
    return true;
}

bool ff_vive_vmux_ps_put_header(uint64_t job, uint64_t profile, uint64_t tier, uint64_t level,
                                uint64_t frame, uint64_t multi)
{
    VVCPTLRecord *p = &vmux_parameters(job)->ptl;
    p->general_profile_idc = profile;
    p->general_tier_flag = tier;
    p->general_level_idc = level;
    p->ptl_frame_only_constraint_flag = frame;
    p->ptl_multilayer_enabled_flag = multi;
    return true;
}

bool ff_vive_vmux_ps_constraints(uint64_t job, uint64_t bytes, uint64_t first, uint64_t last)
{
    VVCPTLRecord *p = &vmux_parameters(job)->ptl;
    p->num_bytes_constraint_info = bytes;
    AV_WB64(p->general_constraint_info, first);
    p->general_constraint_info[8] = last;
    return true;
}

/* The highest omitted level inherits the byte after the active range in
 * the record, including when the active range fills the array. */
bool ff_vive_vmux_ps_next_level(uint64_t job, uint64_t index, uint64_t *value)
{
    const VVCPTLRecord *p = &vmux_parameters(job)->ptl;
    *value = ((const uint8_t *)p)[offsetof(VVCPTLRecord, sublayer_level_idc) + index];
    return true;
}

bool ff_vive_vmux_ps_level(uint64_t job, uint64_t index, uint64_t present, uint64_t value)
{
    uint8_t *p = (uint8_t *)&vmux_parameters(job)->ptl;
    p[offsetof(VVCPTLRecord, ptl_sublayer_level_present_flag) + index] = present;
    p[offsetof(VVCPTLRecord, sublayer_level_idc) + index] = value;
    return true;
}

bool ff_vive_vmux_ps_subprofile(uint64_t job, uint64_t index, uint64_t id)
{
    vmux_parameters(job)->ptl.general_sub_profile_idc[index] = id;
    return true;
}

bool ff_vive_vmux_ps_layers(uint64_t job, uint64_t *count)
{
    *count = vmux_parameters(job)->num_sublayers;
    return true;
}

bool ff_vive_vmux_ps_size(uint64_t job, uint64_t *width, uint64_t *height)
{
    const VVCDecoderConfigurationRecord *r = vmux_parameters(job);
    *width = r->max_picture_width;
    *height = r->max_picture_height;
    return true;
}

bool ff_vive_vmux_ps_put_size(uint64_t job, uint64_t width, uint64_t height)
{
    VVCDecoderConfigurationRecord *r = vmux_parameters(job);
    r->max_picture_width = width;
    r->max_picture_height = height;
    return true;
}

bool ff_vive_vmux_ps_mark(uint64_t job)
{
    vmux_parameters(job)->ptl_present_flag = 1;
    return true;
}

#define FF_VIVE_VMUX_SET(name, field) \
    bool ff_vive_vmux_ps_##name(uint64_t job, uint64_t value) \
    { vmux_parameters(job)->field = value; return true; }
FF_VIVE_VMUX_SET(put_layers, num_sublayers)
FF_VIVE_VMUX_SET(chroma, chroma_format_idc)
FF_VIVE_VMUX_SET(depth, bit_depth_minus8)
FF_VIVE_VMUX_SET(profiles, ptl.ptl_num_sub_profiles)
#undef FF_VIVE_VMUX_SET

typedef FF_VIVE_VMUX_PARAMETER(FFViveVmuxParameterReader);

static int vmux_read_parameter(GetBitContext *gb, VVCDecoderConfigurationRecord *record,
                               FFViveVmuxParameterReader *reader)
{
    FFViveH26xBits bits = ff_vive_h26x_bits(gb);
    uint64_t next;
    if (!reader(bits.data, bits.bytes, bits.pos, bits.limit, (uintptr_t)record, &next))
        return AVERROR_BUG;
    ff_vive_h26x_at(gb, next);
    return 0;
}

#define FF_VIVE_VMUX_PARSE(name) \
    static int vive_vvcc_parse_##name(GetBitContext *gb, VVCDecoderConfigurationRecord *record) \
    { return vmux_read_parameter(gb, record, vive_mux_vvc_##name); }
FF_VIVE_VMUX_PARSE(vps)
FF_VIVE_VMUX_PARSE(sps)
FF_VIVE_VMUX_PARSE(pps)
#undef FF_VIVE_VMUX_PARSE
