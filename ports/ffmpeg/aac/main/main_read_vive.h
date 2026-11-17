/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_main.h"

static int vive_read_main_prediction(AACDecContext *ac,IndividualChannelStream *ics,GetBitContext *gb,int *status)
{
    uint64_t cursor,group,invalid;
    int start=get_bits_count(gb);
    uint64_t cap=UNCHECKED_BITSTREAM_READER ? UINT64_MAX : gb->size_in_bits_plus8;
    size_t bytes=(gb->size_in_bits+7)/8+AV_INPUT_BUFFER_PADDING_SIZE;
    if(!vive_aac_main_read(gb->buffer,bytes,start,cap,ac->oc[1].m4ac.sampling_index,
                           ics->max_sfb,ics->predictor_reset_group,ics->prediction_used,sizeof(ics->prediction_used),
                           &cursor,&group,&invalid))
        return 0;
    skip_bits_long(gb,(int)cursor-start);ics->predictor_reset_group=group;
    if(invalid)av_log(ac->avctx,AV_LOG_ERROR,"Invalid Predictor Reset Group.\n");
    *status=invalid ? AVERROR_INVALIDDATA : 0;
    return 1;
}
