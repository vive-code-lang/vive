/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vvc_mux.h>
#include <vvc_mux_parameters.h>
#include <vvc_mux_writer.h>

typedef struct FFViveVvcMux {
    AVIOContext *pb;
    const uint8_t *input, *data;
    int size, converted_size;
    uint8_t *converted, *rbsp;
    GetBitContext unit;
    VVCDecoderConfigurationRecord record;
} FFViveVvcMux;

static inline FFViveVvcMux *vmux(uint64_t job)
{
    return (FFViveVvcMux *)(uintptr_t)job;
}

bool ff_vive_vmux_open_unit(uint64_t j, uint64_t at, uint64_t n, uint64_t *status, uint64_t *type)
{
    FFViveVvcMux *p = vmux(j);
    uint32_t size = 0;
    p->rbsp = ff_nal_unit_extract_rbsp(p->data + at, n, &size, 2);
    int ret = p->rbsp ? init_get_bits8(&p->unit, p->rbsp, size) : AVERROR(ENOMEM);
    *status = (uint32_t)ret;
    *type = 0;
    if (ret >= 0) {
        skip_bits(&p->unit, 8);
        *type = get_bits(&p->unit, 5);
        skip_bits(&p->unit, 3);
    }
    return true;
}

bool ff_vive_vmux_free_unit(uint64_t j)
{
    av_freep(&vmux(j)->rbsp);
    return true;
}

bool ff_vive_vmux_count(uint64_t j, uint64_t group, uint64_t *n)
{
    *n = vmux(j)->record.arrays[group].num_nalus;
    return true;
}

bool ff_vive_vmux_pointers(uint64_t j, uint64_t group, uint64_t n, uint64_t *status)
{
    VVCCNALUnitArray *a = &vmux(j)->record.arrays[group];
    *status = (uint32_t)av_reallocp_array(&a->nal_unit, n, sizeof(*a->nal_unit));
    return true;
}

bool ff_vive_vmux_lengths(uint64_t j, uint64_t group, uint64_t n, uint64_t *status)
{
    VVCCNALUnitArray *a = &vmux(j)->record.arrays[group];
    *status = (uint32_t)av_reallocp_array(&a->nal_unit_length, n, sizeof(*a->nal_unit_length));
    return true;
}

bool ff_vive_vmux_store(uint64_t j, uint64_t group, uint64_t index,
                       uint64_t at, uint64_t n, uint64_t type)
{
    FFViveVvcMux *p = vmux(j);
    VVCCNALUnitArray *a = &p->record.arrays[group];
    a->nal_unit[index] = p->converted + at;
    a->nal_unit_length[index] = n;
    a->NAL_unit_type = type;
    a->num_nalus++;
    return true;
}

bool ff_vive_vmux_set_complete(uint64_t j, uint64_t group, uint64_t complete)
{
    vmux(j)->record.arrays[group].array_completeness = complete;
    return true;
}

bool ff_vive_vmux_count_array(uint64_t j)
{
    vmux(j)->record.num_of_arrays++;
    return true;
}

#define VVC_MUX_PARAMETER(name) \
bool ff_vive_vmux_##name(uint64_t j, uint64_t *status) \
{ \
    FFViveVvcMux *p = vmux(j); \
    *status = (uint32_t)vive_vvcc_parse_##name(&p->unit, &p->record); \
    return true; \
}
VVC_MUX_PARAMETER(vps)
VVC_MUX_PARAMETER(sps)
VVC_MUX_PARAMETER(pps)
#undef VVC_MUX_PARAMETER

bool ff_vive_vmux_init(uint64_t j, uint64_t width, uint64_t frame_only, uint64_t multilayer)
{
    VVCDecoderConfigurationRecord *r = &vmux(j)->record;
    r->lengthSizeMinusOne = width;
    r->ptl.ptl_frame_only_constraint_flag = frame_only;
    r->ptl.ptl_multilayer_enabled_flag = multilayer;
    return true;
}

bool ff_vive_vmux_release_array(uint64_t j, uint64_t group)
{
    VVCCNALUnitArray *a = &vmux(j)->record.arrays[group];
    a->num_nalus = 0;
    av_freep(&a->nal_unit);
    av_freep(&a->nal_unit_length);
    return true;
}

bool ff_vive_vmux_clear_count(uint64_t j)
{
    vmux(j)->record.num_of_arrays = 0;
    return true;
}

bool ff_vive_vmux_write(uint64_t j, uint64_t *ret)
{
    FFViveVvcMux *p = vmux(j);
    *ret = (uint32_t)vive_vvcc_write(p->pb, &p->record);
    return true;
}

bool ff_vive_vmux_invalid(uint64_t *status)
{
    *status = (uint32_t)AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_vmux_copy(uint64_t j)
{
    FFViveVvcMux *p = vmux(j);
    avio_write(p->pb, p->input, p->size);
    return true;
}
#define FFMUX_HOST(name) ff_vive_vmux_##name
#define FFMUX_SURFACE(name) vive_vvc_mux_##name
#define FFMUX_CONTEXT FFViveVvcMux
#define FFMUX_JOB vmux
#define FFMUX_BUFFER ff_vvc_annexb2mp4_buf
#define FFMUX_SAMPLE ff_vvc_annexb2mp4
#include <h26x_mux_sample.h>

int ff_isom_write_vvcc(AVIOContext *pb, const uint8_t *data, int size, int completeness)
{
    FFViveVvcMux job = { .pb = pb, .input = data, .data = data, .size = size };
    uint64_t status;
    return vive_vvc_mux_configuration(data, FFMAX(size, 0), (uintptr_t)&job, (uint32_t)completeness, &status) ?
           (int32_t)status : AVERROR_INVALIDDATA;
}
