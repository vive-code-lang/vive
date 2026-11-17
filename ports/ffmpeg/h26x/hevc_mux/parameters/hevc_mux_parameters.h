/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_mux_parameters.h>
#include <h26x_bit_context.h>

typedef struct FFViveMuxParameter {
    HEVCDecoderConfigurationRecord *record;
    HVCCNALUnit *nal;
} FFViveMuxParameter;

static inline FFViveMuxParameter *hmux_parameter(uint64_t job)
{
    return (FFViveMuxParameter *)(uintptr_t)job;
}

bool ff_vive_hmux_ptl_values(uint64_t job, uint64_t *tier, uint64_t *level, uint64_t *profile,
                            uint64_t *compat, uint64_t *constraints)
{
    HEVCDecoderConfigurationRecord *r = hmux_parameter(job)->record;
    *tier = r->general_tier_flag;
    *level = r->general_level_idc;
    *profile = r->general_profile_idc;
    *compat = r->general_profile_compatibility_flags;
    *constraints = r->general_constraint_indicator_flags;
    return true;
}

bool ff_vive_hmux_save_ptl(uint64_t job, uint64_t space, uint64_t tier, uint64_t profile,
                          uint64_t compat, uint64_t constraints, uint64_t level)
{
    HEVCDecoderConfigurationRecord *r = hmux_parameter(job)->record;
    r->general_profile_space = space;
    r->general_tier_flag = tier;
    r->general_profile_idc = profile;
    r->general_profile_compatibility_flags = compat;
    r->general_constraint_indicator_flags = constraints;
    r->general_level_idc = level;
    return true;
}

#define FF_VIVE_HMUX_GET(name, member) \
    bool ff_vive_hmux_##name(uint64_t job, uint64_t *value) \
    { *value = hmux_parameter(job)->member; return true; }
#define FF_VIVE_HMUX_SET(name, member) \
    bool ff_vive_hmux_##name(uint64_t job, uint64_t value) \
    { hmux_parameter(job)->member = value; return true; }
FF_VIVE_HMUX_GET(segmentation, record->min_spatial_segmentation_idc)
FF_VIVE_HMUX_GET(temporal, record->numTemporalLayers)
FF_VIVE_HMUX_SET(save_segmentation, record->min_spatial_segmentation_idc)
FF_VIVE_HMUX_SET(save_layers, record->numTemporalLayers)
FF_VIVE_HMUX_SET(save_id, nal->parameter_set_id)
FF_VIVE_HMUX_SET(save_vps_layers, nal->vps_max_sub_layers_minus1)
FF_VIVE_HMUX_SET(save_alpha, record->alpha_layer_nuh_id)
FF_VIVE_HMUX_SET(save_nested, record->temporalIdNested)
FF_VIVE_HMUX_SET(save_parallelism, record->parallelismType)
#undef FF_VIVE_HMUX_GET
#undef FF_VIVE_HMUX_SET

bool ff_vive_hmux_context(uint64_t job, uint64_t *layer, uint64_t *count)
{
    FFViveMuxParameter *p = hmux_parameter(job);
    *layer = p->nal->nuh_layer_id;
    *count = p->record->arrays[VPS_INDEX].numNalus;
    return true;
}

bool ff_vive_hmux_vps_entry(uint64_t job, uint64_t index, uint64_t *id, uint64_t *layers)
{
    const HVCCNALUnit *nal = &hmux_parameter(job)->record->arrays[VPS_INDEX].nal[index];
    *id = nal->parameter_set_id;
    *layers = nal->vps_max_sub_layers_minus1;
    return true;
}

bool ff_vive_hmux_save_chroma(uint64_t job, uint64_t format, uint64_t luma, uint64_t chroma)
{
    HEVCDecoderConfigurationRecord *r = hmux_parameter(job)->record;
    r->chromaFormat = format;
    r->bitDepthLumaMinus8 = luma;
    r->bitDepthChromaMinus8 = chroma;
    return true;
}

typedef FF_VIVE_HMUX_PARAMETER(FFViveMuxParameterReader);

static int hmux_read_parameter(GetBitContext *gb, HVCCNALUnit *nal,
                               HEVCDecoderConfigurationRecord *record,
                               FFViveMuxParameterReader *reader)
{
    FFViveH26xBits bits = ff_vive_h26x_bits(gb);
    FFViveMuxParameter ctx = { record, nal };
    uint64_t pos, bad;
    if (!reader(bits.data, bits.bytes, bits.pos, bits.end, bits.limit,
                (uintptr_t)&ctx, &pos, &bad))
        return AVERROR_BUG;
    ff_vive_h26x_at(gb, pos);
    return bad ? AVERROR_INVALIDDATA : 0;
}

#define FF_VIVE_HMUX_READER(name) \
    static int vive_hvcc_parse_##name(GetBitContext *bits, HVCCNALUnit *nal, \
                                     HEVCDecoderConfigurationRecord *record) \
    { return hmux_read_parameter(bits, nal, record, vive_mux_hevc_##name); }
FF_VIVE_HMUX_READER(vps)
FF_VIVE_HMUX_READER(sps)
FF_VIVE_HMUX_READER(pps)
#undef FF_VIVE_HMUX_READER
