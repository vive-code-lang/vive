/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_MPS_LOSSLESS_ADAPTER_H
#define VIVE_AAC_MPS_LOSSLESS_ADAPTER_H

MPS_LEAF(row, uint64_t job, uint64_t member, uint64_t row, uint64_t *data)
{
    AACMPSLosslessData *ld = ((AACMPSRead *)(uintptr_t)job)->ld;
    switch (member) {
    case 0: *data = (uintptr_t)ld->data_mode; break;
    case 1: *data = (uintptr_t)ld->freq_res; break;
    case 2: *data = (uintptr_t)ld->last_data; break;
    default: *data = (uintptr_t)&ld->data[row]; break;
    }
    return true;
}

MPS_LEAF(coarse, uint64_t job, uint64_t index, uint64_t *value)
{
    AACMPSLosslessData *ld = ((AACMPSRead *)(uintptr_t)job)->ld;
    *value = index == MPS_MAX_PARAM_SETS ? ld->quant_coarse_prev : ld->coarse_quant[index];
    return true;
}

MPS_LEAF(set_coarse, uint64_t job, uint64_t index, uint64_t value)
{
    AACMPSLosslessData *ld = ((AACMPSRead *)(uintptr_t)job)->ld;
    if (index == MPS_MAX_PARAM_SETS) ld->quant_coarse_prev = value;
    else ld->coarse_quant[index] = value;
    return true;
}

MPS_LEAF(freq, uint64_t job, uint64_t stride, uint64_t start, uint64_t stop,
         uint64_t *data, uint64_t *count)
{
    int16_t *map = ((AACMPSRead *)(uintptr_t)job)->strides;
    *data = (uintptr_t)map;
    *count = get_freq_strides(map, stride, start, stop);
    return true;
}

int ff_aac_ec_data_dec(GetBitContext *gb, AACMPSLosslessData *ld,
                       enum AACMPSDataType kind, int def,
                       int start, int stop, int frame_indep_flag, int independent, int sets)
{
    AACMPSRead job = { .gb = gb, .ld = ld };
    uint64_t status;
    return vive_aac_mps_ec_data((uintptr_t)&job, kind, def, start, stop,
                                independent, sets, &status) ? (int)status : AVERROR_BUG;
}
#undef MPS_LEAF
#endif
