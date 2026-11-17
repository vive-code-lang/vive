/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_ltp.h"

static int vive_read_ltp(AACDecContext *ac, LongTermPrediction *ltp, GetBitContext *gb, int max_sfb)
{
    uint64_t cursor, lag, coef;
    int start=get_bits_count(gb);
    int number=CONFIG_AAC_FIXED_DECODER && ac->is_fixed ? 2 : CONFIG_AAC_DECODER;
    uint64_t cap=UNCHECKED_BITSTREAM_READER ? UINT64_MAX : gb->size_in_bits_plus8;
    size_t bytes=(gb->size_in_bits+7)/8 + AV_INPUT_BUFFER_PADDING_SIZE;
    if (!vive_aac_ltp_read(gb->buffer,bytes,start,cap,max_sfb,number,(uint8_t *)ltp->used,
                           sizeof(ltp->used),&cursor,&lag,&coef))
        return 0;
    ltp->lag=lag;
    if (number) {
        uint32_t bits=coef;
        memcpy(&ltp->coef,&bits,sizeof(bits));
    }
    skip_bits_long(gb,(int)cursor-start);
    return 1;
}
