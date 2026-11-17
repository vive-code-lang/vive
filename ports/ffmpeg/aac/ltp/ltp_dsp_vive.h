/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_ltp.h"

static int AAC_RENAME(vive_prepare_ltp)(SingleChannelElement *sce, INTFLOAT *time)
{
    uint64_t written;
    uint32_t coefficient;
    memcpy(&coefficient,&sce->ics.ltp.AAC_RENAME(coef),sizeof(coefficient));
    return AAC_RENAME(vive_aac_ltp_prepare)((const uint8_t *)sce->AAC_RENAME(ltp_state),sizeof(sce->AAC_RENAME(ltp_state)),
            (uint8_t *)time,2048*sizeof(*time),sce->ics.ltp.lag,coefficient,HAVE_BIGENDIAN,&written);
}

static int AAC_RENAME(vive_window_ltp)(IndividualChannelStream *ics, INTFLOAT *time,
                                       const INTFLOAT *left, const INTFLOAT *left_short,
                                       const INTFLOAT *right, const INTFLOAT *right_short)
{
    uint32_t staged[2048];
    uint64_t written;
    return AAC_RENAME(vive_aac_ltp_window)((uint8_t *)time,sizeof(staged),
            (const uint8_t *)left,1024*sizeof(*left),(const uint8_t *)left_short,128*sizeof(*left_short),
            (const uint8_t *)right,1024*sizeof(*right),(const uint8_t *)right_short,128*sizeof(*right_short),
            ics->window_sequence[0],HAVE_BIGENDIAN,(uint8_t *)staged,sizeof(staged),&written);
}

static int AAC_RENAME(vive_mix_ltp)(SingleChannelElement *sce, const INTFLOAT *prediction)
{
    uint32_t staged[1024];
    uint64_t written;
    const IndividualChannelStream *ics=&sce->ics;
    return AAC_RENAME(vive_aac_ltp_mix)((uint8_t *)sce->AAC_RENAME(coeffs),sizeof(sce->AAC_RENAME(coeffs)),
            (const uint8_t *)prediction,sizeof(staged),(const uint8_t *)ics->ltp.used,sizeof(ics->ltp.used),
            (const uint8_t *)ics->swb_offset,((size_t)ics->num_swb+1)*sizeof(*ics->swb_offset),
            ics->max_sfb,HAVE_BIGENDIAN,(uint8_t *)staged,sizeof(staged),&written);
}

static int AAC_RENAME(vive_update_ltp)(AACDecContext *ac, SingleChannelElement *sce,
                                        const INTFLOAT *long_window, const INTFLOAT *short_window)
{
    uint32_t staged[1024];
    uint64_t written;
    return AAC_RENAME(vive_aac_ltp_update)((const uint8_t *)sce->AAC_RENAME(saved),sizeof(sce->AAC_RENAME(saved)),
            (const uint8_t *)ac->AAC_RENAME(buf_mdct),sizeof(ac->AAC_RENAME(buf_mdct)),
            (const uint8_t *)long_window,1024*sizeof(*long_window),(const uint8_t *)short_window,128*sizeof(*short_window),
            (const uint8_t *)sce->AAC_RENAME(output),1024*sizeof(*long_window),sce->ics.window_sequence[0],
            (uint8_t *)sce->AAC_RENAME(ltp_state),sizeof(sce->AAC_RENAME(ltp_state)),
            (uint8_t *)sce->AAC_RENAME(coeffs),sizeof(sce->AAC_RENAME(coeffs)),(uint8_t *)staged,sizeof(staged),
            HAVE_BIGENDIAN,&written);
}
