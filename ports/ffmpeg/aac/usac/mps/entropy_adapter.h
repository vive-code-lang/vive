/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_MPS_ENTROPY_ADAPTER_H
#define VIVE_AAC_MPS_ENTROPY_ADAPTER_H
#include "vive_aac_mps.h"

typedef struct AACMPSRead {
    GetBitContext *gb;
    AACMPSLosslessData *ld;
    int16_t scratch[8][MPS_MAX_PARAM_BANDS];
    int16_t strides[MPS_MAX_PARAM_BANDS + 1];
} AACMPSRead;

#define MPS_LEAF(name, ...) \
    bool ff_vive_aac_mps_##name(__VA_ARGS__); bool ff_vive_aac_mps_##name(__VA_ARGS__)

MPS_LEAF(bits, uint64_t job, uint64_t width, uint64_t *value)
{
    GetBitContext *gb = ((AACMPSRead *)(uintptr_t)job)->gb;
    *value = width == 1 ? get_bits1(gb) : get_bits(gb, width);
    return true;
}

MPS_LEAF(scratch, uint64_t job, uint64_t index, uint64_t *data)
{
    *data = (uintptr_t)((AACMPSRead *)(uintptr_t)job)->scratch[index];
    return true;
}

MPS_LEAF(u16, uint64_t data, uint64_t index, uint64_t *value)
{
    *value = (uint16_t)((const int16_t *)(uintptr_t)data)[index];
    return true;
}

MPS_LEAF(put16, uint64_t data, uint64_t index, uint64_t value)
{
    ((int16_t *)(uintptr_t)data)[index] = (int16_t)value;
    return true;
}

MPS_LEAF(book, uint64_t index, uint64_t pair, uint64_t freq, uint64_t *value)
{
    const int16_t (*table)[2];
    switch (index) {
    case 0: table = ff_aac_hcod_firstband_CLD; break;
    case 1: table = ff_aac_hcod_firstband_ICC; break;
    case 2: table = ff_aac_hcod_firstband_IPD; break;
    case 3: table = ff_aac_hcod1D_CLD[freq]; break;
    case 4: table = ff_aac_hcod1D_ICC; break;
    case 5: table = ff_aac_hcod1D_IPD[freq]; break;
    case 6: table = ff_aac_hcod_lav_idx; break;
    case 7: table = ff_aac_hcod2D_reshape; break;
    case 8: table = ff_aac_hcod2D_CLD_03[pair][freq]; break;
    case 9: table = ff_aac_hcod2D_CLD_05[pair][freq]; break;
    case 10: table = ff_aac_hcod2D_CLD_07[pair][freq]; break;
    case 11: table = ff_aac_hcod2D_CLD_09[pair][freq]; break;
    case 12: table = ff_aac_hcod2D_ICC_01[pair][freq]; break;
    case 13: table = ff_aac_hcod2D_ICC_03[pair][freq]; break;
    case 14: table = ff_aac_hcod2D_ICC_05[pair][freq]; break;
    case 15: table = ff_aac_hcod2D_ICC_07[pair][freq]; break;
    case 16: table = ff_aac_hcod2D_IPD_01[pair][freq]; break;
    case 17: table = ff_aac_hcod2D_IPD_03[pair][freq]; break;
    case 18: table = ff_aac_hcod2D_IPD_05[pair][freq]; break;
    case 19: table = ff_aac_hcod2D_IPD_07[pair][freq]; break;
    default: av_unreachable("invalid MPS codebook");
    }
    *value = (uintptr_t)table;
    return true;
}

int ff_aac_huff_dec_reshape(GetBitContext *gb, int16_t *out_data, int nb_val)
{
    AACMPSRead job = { .gb = gb };
    uint64_t status;
    return vive_aac_mps_reshape((uintptr_t)&job, (uintptr_t)out_data,
                                nb_val, &status) ? (int)status : AVERROR_BUG;
}
#endif
