/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_stereo.h"
#include "libavutil/intfloat.h"

static int AAC_RENAME(vive_stereo)(AACDecContext *ac,ChannelElement *cpe,int intensity,int present)
{
    SingleChannelElement *l=&cpe->ch[0],*r=&cpe->ch[1];
    IndividualChannelStream *ics=intensity?&r->ics:&l->ics;
    INTFLOAT *a=l->AAC_RENAME(coeffs),*b=r->AAC_RENAME(coeffs);
    int bands=intensity?ics->max_sfb:cpe->max_sfb_ste;
    uint64_t next=0,at,n,polarity,raw,complete;
    do {
        if(!AAC_RENAME(vive_aac_stereo_apply)((uint8_t *)a,sizeof(l->AAC_RENAME(coeffs)),
                (uint8_t *)b,sizeof(r->AAC_RENAME(coeffs)),(const uint8_t *)ics->swb_offset,
                ((size_t)ics->num_swb+1)*sizeof(*ics->swb_offset),ics->group_len,sizeof(ics->group_len),
                cpe->ms_mask,sizeof(cpe->ms_mask),(const uint8_t *)l->band_type,sizeof(l->band_type),
                (const uint8_t *)r->band_type,sizeof(r->band_type),(const uint8_t *)r->AAC_RENAME(sf),
                sizeof(r->AAC_RENAME(sf)),ics->num_window_groups,bands,sizeof(*l->band_type),intensity,
                present,HAVE_BIGENDIAN,next,&next,&at,&n,&polarity,&raw,&complete))
            return 0;
        if(!complete){
#if USE_FIXED
            if(intensity)subband_scale(b+at,a+at,(int32_t)polarity*(int32_t)raw,23,n,ac->avctx);
            else ac->fdsp->butterflies_fixed(a+at,b+at,n);
#else
            if(intensity)ac->fdsp->vector_fmul_scalar(b+at,a+at,(int32_t)polarity*av_int2float(raw),n);
            else ac->fdsp->butterflies_float(a+at,b+at,n);
#endif
        }
    } while(!complete);
    return 1;
}
