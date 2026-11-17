/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_MPS_INDEX_ADAPTER_H
#define VIVE_AAC_MPS_INDEX_ADAPTER_H
#include "vive_aac_mps.h"

typedef struct ViveMPSIndex {
    AACMPSLosslessData *ld;
    const int *time;
} ViveMPSIndex;

#define MPS_INDEX(name, ...) \
    bool ff_vive_mpsi_##name(__VA_ARGS__); \
    bool ff_vive_mpsi_##name(__VA_ARGS__)
#define MPS_INDEX_JOB ((ViveMPSIndex *)(uintptr_t)job)

MPS_INDEX(mode, uint64_t job, uint64_t set, uint64_t *mode)
{
    *mode = (uint16_t)MPS_INDEX_JOB->ld->data_mode[set];
    return true;
}
MPS_INDEX(coarse, uint64_t job, uint64_t set, uint64_t *coarse)
{
    *coarse = (uint16_t)MPS_INDEX_JOB->ld->coarse_quant_no[set];
    return true;
}
MPS_INDEX(set_coarse, uint64_t job, uint64_t set, uint64_t coarse)
{
    MPS_INDEX_JOB->ld->coarse_quant_no[set] = coarse;
    return true;
}
MPS_INDEX(history_coarse, uint64_t job, uint64_t coarse)
{
    MPS_INDEX_JOB->ld->quant_coarse_prev = coarse;
    return true;
}
MPS_INDEX(get_history_coarse, uint64_t job, uint64_t *coarse)
{
    *coarse = MPS_INDEX_JOB->ld->quant_coarse_prev;
    return true;
}
MPS_INDEX(history, uint64_t job, uint64_t band, uint64_t *value)
{
    *value = (uint16_t)MPS_INDEX_JOB->ld->last_data[band];
    return true;
}
MPS_INDEX(set_history, uint64_t job, uint64_t band, uint64_t value)
{
    MPS_INDEX_JOB->ld->last_data[band] = (int16_t)value;
    return true;
}
MPS_INDEX(set, uint64_t job, uint64_t set, uint64_t *resolution, uint64_t *coarse)
{
    *resolution = (uint16_t)MPS_INDEX_JOB->ld->freq_res[set];
    *coarse = MPS_INDEX_JOB->ld->coarse_quant[set];
    return true;
}
MPS_INDEX(index, uint64_t job, uint64_t set, uint64_t band, uint64_t *value)
{
    *value = (uint16_t)MPS_INDEX_JOB->ld->data[set][band];
    return true;
}
MPS_INDEX(time, uint64_t job, uint64_t set, uint64_t *time)
{
    *time = (uint32_t)MPS_INDEX_JOB->time[set];
    return true;
}
MPS_INDEX(repeat, uint64_t job, uint64_t set, uint64_t previous)
{
    MPS_INDEX_JOB->ld->coarse_quant[set] = MPS_INDEX_JOB->ld->coarse_quant[previous];
    return true;
}
#undef MPS_INDEX
#undef MPS_INDEX_JOB

static int get_freq_strides(int16_t *freq_strides, int band_stride, int start_band, int end_band)
{
    uint64_t count;
    av_assert0(vive_aac_mps_freq_strides((uint8_t *)freq_strides, (MPS_MAX_PARAM_BANDS + 1) * sizeof(*freq_strides),
                                        band_stride, start_band, end_band, HAVE_BIGENDIAN, &count));
    return count;
}

int ff_aac_map_index_data(AACMPSLosslessData *ld, enum AACMPSDataType data_type,
                          int dst_idx[MPS_MAX_PARAM_SETS][MPS_MAX_PARAM_BANDS],
                          int default_value, int start_band, int stop_band,
                          int nb_param_sets, const int *param_set_idx, int extend_frame)
{
    ViveMPSIndex job = { ld, param_set_idx };
    int16_t scratch[MPS_MAX_PARAM_SETS][MPS_MAX_PARAM_BANDS] = {{0}};
    uint64_t status;
    if (!vive_aac_mps_map_indices((uintptr_t)&job, (uint8_t *)dst_idx, MPS_MAX_PARAM_SETS * sizeof(*dst_idx),
                                  (uint8_t *)scratch, sizeof(scratch), data_type, (uint32_t)default_value,
                                  start_band, stop_band, (uint32_t)nb_param_sets, extend_frame,
                                  HAVE_BIGENDIAN, &status))
        return AVERROR(EINVAL);
    return (int32_t)status;
}
#endif
