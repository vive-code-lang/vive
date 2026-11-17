/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_evc_mux.h>

typedef struct FFViveEvcGroup {
    const uint8_t **nal;
    uint16_t *length;
} FFViveEvcGroup;
typedef struct FFViveEvcMux {
    AVIOContext *pb;
    const uint8_t *src;
    uint8_t header[18 + 4 * 2];
    FFViveEvcGroup group[4];
} FFViveEvcMux;

static inline FFViveEvcMux *evcmux(uint64_t job)
{
    return (FFViveEvcMux *)(uintptr_t)job;
}

bool ff_vive_evcmux_grow(uint64_t job, uint64_t index, uint64_t lengths, uint64_t count, uint64_t *status)
{
    FFViveEvcGroup *g = &evcmux(job)->group[index];
    *status = (uint32_t)(lengths ? av_reallocp_array(&g->length, count, sizeof(*g->length))
                                 : av_reallocp_array(&g->nal, count, sizeof(*g->nal)));
    return true;
}

bool ff_vive_evcmux_store(uint64_t job, uint64_t index, uint64_t i, uint64_t offset, uint64_t length)
{
    FFViveEvcMux *m = evcmux(job);
    m->group[index].nal[i] = m->src + offset;
    m->group[index].length[i] = length;
    return true;
}

bool ff_vive_evcmux_release(uint64_t job, uint64_t index)
{
    FFViveEvcGroup *g = &evcmux(job)->group[index];
    av_freep(&g->nal);
    av_freep(&g->length);
    return true;
}

bool ff_vive_evcmux_size(uint64_t job, uint64_t index, uint64_t i, uint64_t *length)
{
    *length = evcmux(job)->group[index].length[i];
    return true;
}

bool ff_vive_evcmux_trace(uint64_t job, uint64_t field, uint64_t group, uint64_t index, uint64_t value)
{
    static const char *const scalar[] = {
        "configurationVersion:                %u\n", "profile_idc:                         %u\n",
        "level_idc:                           %u\n", "toolset_idc_h:                       %u\n",
        "toolset_idc_l:                        %u\n", "chroma_format_idc:                    %u\n",
        "bit_depth_luma_minus8:               %u\n", "bit_depth_chroma_minus8:             %u\n",
        "pic_width_in_luma_samples:           %u\n", "pic_height_in_luma_samples:          %u\n",
        "lengthSizeMinusOne:                  %u\n", "num_of_arrays:                       %u\n",
    };
    static const char *const array[] = {
        "array_completeness[%u]:               %u\n", "NAL_unit_type[%u]:                    %u\n",
        "numNalus[%u]:                         %u\n",
    };
    if (field < 12)
        av_log(NULL, AV_LOG_TRACE, scalar[field], (unsigned)value);
    else if (field < 15)
        av_log(NULL, AV_LOG_TRACE, array[field - 12], (unsigned)group, (unsigned)value);
    else
        av_log(NULL, AV_LOG_TRACE, "nalUnitLength[%u][%u]:                 %u\n",
               (unsigned)group, (unsigned)index, (unsigned)value);
    return true;
}

bool ff_vive_evcmux_source(uint64_t job, uint64_t size)
{
    FFViveEvcMux *m = evcmux(job);
    avio_write(m->pb, m->src, size);
    return true;
}
bool ff_vive_evcmux_field(uint64_t job, uint64_t width, uint64_t value)
{
    AVIOContext *pb = evcmux(job)->pb;
    if (width == 1)
        avio_w8(pb, value);
    else if (width == 2)
        avio_wb16(pb, value);
    else
        avio_wb32(pb, value);
    return true;
}
bool ff_vive_evcmux_nal(uint64_t job, uint64_t index, uint64_t i)
{
    FFViveEvcMux *m = evcmux(job);
    avio_write(m->pb, m->group[index].nal[i], m->group[index].length[i]);
    return true;
}

int ff_isom_write_evcc(AVIOContext *pb, const uint8_t *data, int size, int complete)
{
    FFViveEvcMux m = { .pb = pb, .src = data };
    size_t padded_size = size > 0 ? (size_t)size + AV_INPUT_BUFFER_PADDING_SIZE : 0;
    unsigned reader_max = (INT_MAX - AV_INPUT_BUFFER_PADDING_SIZE * 8 - 1) / 8;
    uint64_t status;
    return vive_evc_mux_record(data, padded_size, m.header, sizeof(m.header), (uintptr_t)&m,
                               (uint32_t)size, complete, reader_max, UNCHECKED_BITSTREAM_READER, &status)
         ? (int32_t)status : AVERROR_BUG;
}
