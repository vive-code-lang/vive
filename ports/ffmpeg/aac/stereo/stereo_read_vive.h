/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_stereo.h"

static int vive_stereo_mode(ChannelElement *cpe,GetBitContext *gb,int *mode)
{
    IndividualChannelStream *ics=&cpe->ch[0].ics;
    uint64_t end,present,bands;
    int start=get_bits_count(gb);
    size_t bytes=(gb->size_in_bits+7)/8+AV_INPUT_BUFFER_PADDING_SIZE;
    uint64_t cap=UNCHECKED_BITSTREAM_READER?UINT64_MAX:gb->size_in_bits_plus8;
    if(!vive_aac_stereo_read(gb->buffer,bytes,start,cap,ics->num_window_groups,ics->max_sfb,
                             cpe->max_sfb_ste,cpe->ms_mask,sizeof(cpe->ms_mask),&end,&present,&bands))
        return 0;
    skip_bits_long(gb,(int)end-start);cpe->max_sfb_ste=bands;*mode=present;
    return 1;
}
