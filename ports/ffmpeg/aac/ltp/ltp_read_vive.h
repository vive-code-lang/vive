/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_ltp.h"

static void vive_read_ltp(AACDecContext *ac, LongTermPrediction *ltp, GetBitContext *gb, int max_sfb)
{
    uint64_t lag, coefficient;
    int precision = CONFIG_AAC_FIXED_DECODER && ac->is_fixed ? 2 : CONFIG_AAC_DECODER;
    if (vive_aac_ltp_read((uintptr_t)gb, max_sfb, precision, (uint8_t *)ltp->used,
                          sizeof(ltp->used), &lag, &coefficient)) {
        ltp->lag = lag;
        if (precision) {
            uint32_t bits = coefficient;
            memcpy(&ltp->coef, &bits, sizeof(bits));
        }
    }
}
