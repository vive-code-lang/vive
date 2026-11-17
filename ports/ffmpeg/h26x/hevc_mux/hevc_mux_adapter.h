/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_mux.h>
#include <hevc_mux_parameters.h>

typedef struct FFViveHevcMux {
    void *logctx;
    AVIOContext *pb;
    const uint8_t *input, *data;
    int size, converted_size;
    uint8_t *converted, *rbsp;
    GetBitContext reader, unit;
    HEVCDecoderConfigurationRecord record;
    uint16_t included[NB_ARRAYS];
} FFViveHevcMux;

static inline FFViveHevcMux *hmux(uint64_t j)
{
    return (FFViveHevcMux *)(uintptr_t)j;
}

bool ff_vive_hmux_init(uint64_t j, uint64_t version, uint64_t width,
                      uint64_t compatibility, uint64_t constraints, uint64_t segment)
{
    HEVCDecoderConfigurationRecord *r = &hmux(j)->record;
    r->configurationVersion = version;
    r->lengthSizeMinusOne = width;
    r->general_profile_compatibility_flags = compatibility;
    r->general_constraint_indicator_flags = constraints;
    r->min_spatial_segmentation_idc = segment;
    return true;
}

bool ff_vive_hmux_profile(uint64_t j, uint64_t space, uint64_t tier, uint64_t profile,
                         uint64_t compatibility, uint64_t constraints, uint64_t level)
{
    HEVCDecoderConfigurationRecord *r = &hmux(j)->record;
    r->general_profile_space = space;
    r->general_tier_flag = tier;
    r->general_profile_idc = profile;
    r->general_profile_compatibility_flags = compatibility;
    r->general_constraint_indicator_flags = constraints;
    r->general_level_idc = level;
    return true;
}

bool ff_vive_hmux_layout(uint64_t j, uint64_t segment, uint64_t parallel, uint64_t chroma,
                        uint64_t luma, uint64_t depth, uint64_t rate, uint64_t constant,
                        uint64_t layers, uint64_t nested, uint64_t width)
{
    HEVCDecoderConfigurationRecord *r = &hmux(j)->record;
    r->min_spatial_segmentation_idc = segment;
    r->parallelismType = parallel;
    r->chromaFormat = chroma;
    r->bitDepthLumaMinus8 = luma;
    r->bitDepthChromaMinus8 = depth;
    r->avgFrameRate = rate;
    r->constantFrameRate = constant;
    r->numTemporalLayers = layers;
    r->temporalIdNested = nested;
    r->lengthSizeMinusOne = width;
    return true;
}

bool ff_vive_hmux_bits(uint64_t j, uint64_t *status)
{
    FFViveHevcMux *p = hmux(j);
    int ret = init_get_bits8(&p->reader, p->input, p->size);
    if (ret >= 0)
        skip_bits_long(&p->reader, 23 * 8);
    *status = (uint32_t)ret;
    return true;
}

bool ff_vive_hmux_take(uint64_t j, uint64_t width, uint64_t *value)
{
    *value = get_bits(&hmux(j)->reader, width);
    return true;
}

bool ff_vive_hmux_cursor(uint64_t j, uint64_t *at, uint64_t *remaining)
{
    GetBitContext *gb = &hmux(j)->reader;
    *at = get_bits_count(gb) / 8;
    *remaining = (uint32_t)(get_bits_left(gb) / 8);
    return true;
}

bool ff_vive_hmux_advance(uint64_t j, uint64_t bytes)
{
    skip_bits_long(&hmux(j)->reader, bytes * 8);
    return true;
}

bool ff_vive_hmux_open_unit(uint64_t j, uint64_t at, uint64_t size,
                            uint64_t *status, uint64_t *type, uint64_t *layer)
{
    FFViveHevcMux *p = hmux(j);
    uint32_t len = 0;
    p->rbsp = ff_nal_unit_extract_rbsp(p->data + at, size, &len, 2);
    int ret = p->rbsp ? init_get_bits8(&p->unit, p->rbsp, len) : AVERROR(ENOMEM);
    *status = (uint32_t)ret;
    *type = *layer = 0;
    if (ret >= 0) {
        skip_bits1(&p->unit);
        *type = get_bits(&p->unit, 6);
        *layer = get_bits(&p->unit, 6);
        skip_bits(&p->unit, 3);
    }
    return true;
}

bool ff_vive_hmux_release_unit(uint64_t j)
{
    av_freep(&hmux(j)->rbsp);
    return true;
}

bool ff_vive_hmux_alpha(uint64_t j, uint64_t *layer)
{
    *layer = hmux(j)->record.alpha_layer_nuh_id;
    return true;
}

bool ff_vive_hmux_reserve(uint64_t j, uint64_t group, uint64_t *status, uint64_t *index)
{
    HVCCNALUnitArray *a = &hmux(j)->record.arrays[group];
    *index = a->numNalus;
    *status = (uint32_t)av_reallocp_array(&a->nal, a->numNalus + 1, sizeof(*a->nal));
    return true;
}

bool ff_vive_hmux_store(uint64_t j, uint64_t group, uint64_t index, uint64_t pos,
                        uint64_t size, uint64_t layer)
{
    FFViveHevcMux *p = hmux(j);
    HVCCNALUnitArray *a = &p->record.arrays[group];
    a->nal[index].nalUnit = p->data + pos;
    a->nal[index].nalUnitLength = size;
    a->nal[index].nuh_layer_id = layer;
    a->numNalus++;
    return true;
}

bool ff_vive_hmux_install(uint64_t j, uint64_t group, uint64_t kind, uint64_t complete)
{
    HEVCDecoderConfigurationRecord *r = &hmux(j)->record;
    r->numOfArrays++;
    r->arrays[group].NAL_unit_type = kind;
    r->arrays[group].array_completeness = complete;
    return true;
}

#define HEVC_MUX_PARAMETER(NAME) \
bool ff_vive_hmux_##NAME(uint64_t j, uint64_t group, uint64_t index, uint64_t *status) \
{ \
    FFViveHevcMux *p = hmux(j); \
    *status = (uint32_t)vive_hvcc_parse_##NAME(&p->unit, &p->record.arrays[group].nal[index], &p->record); \
    return true; \
}
HEVC_MUX_PARAMETER(vps)
HEVC_MUX_PARAMETER(sps)
HEVC_MUX_PARAMETER(pps)
#undef HEVC_MUX_PARAMETER

bool ff_vive_hmux_release_group(uint64_t j, uint64_t group)
{
    HVCCNALUnitArray *a = &hmux(j)->record.arrays[group];
    a->numNalus = 0;
    av_freep(&a->nal);
    return true;
}

bool ff_vive_hmux_write(uint64_t j, uint64_t flags, uint64_t *status)
{
    return vive_hevc_mux_write(j, flags, status);
}

bool ff_vive_hmux_invalid(uint64_t *status)
{
    *status = (uint32_t)AVERROR_INVALIDDATA;
    return true;
}

#define FFMUX_HOST(name) ff_vive_hmux_##name
#define FFMUX_SURFACE(name) vive_hevc_mux_##name
#define FFMUX_CONTEXT FFViveHevcMux
#define FFMUX_JOB hmux
#define FFMUX_BUFFER ff_hevc_annexb2mp4_buf
#define FFMUX_SAMPLE ff_hevc_annexb2mp4
#include <h26x_mux_sample.h>

static int hmux_configuration(void *logctx, AVIOContext *pb, const uint8_t *input, int size, int flags)
{
    FFViveHevcMux job = { .logctx = logctx, .pb = pb, .input = input, .data = input, .size = size };
    uint64_t status;
    return vive_hevc_mux_configuration(input, FFMAX(size, 0), (uintptr_t)&job, flags, &status) ?
           (int32_t)status : AVERROR_INVALIDDATA;
}

int ff_isom_write_hvcc(AVIOContext *pb, const uint8_t *data, int size, int complete, void *logctx)
{
    return hmux_configuration(logctx, pb, data, size, !!complete * FLAG_ARRAY_COMPLETENESS);
}

int ff_isom_write_lhvc(AVIOContext *pb, const uint8_t *data, int size, int complete, void *logctx)
{
    return hmux_configuration(logctx, pb, data, size, !!complete * FLAG_ARRAY_COMPLETENESS | FLAG_IS_LHVC);
}

#include <hevc_mux_io.h>
