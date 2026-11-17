/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_main.h"
#include "vive_aac_fp_contract.h"

static int AAC_RENAME(vive_main_prediction)(AACDecContext *ac,SingleChannelElement *sce)
{
    IndividualChannelStream *ics=&sce->ics;
    PredictorState *states=sce->AAC_RENAME(predictor_state);
    uint64_t band=0,bin=0,enabled,complete;
    int profile=vive_aac_fp_contract();
    if(profile<0)return 0;
#if !USE_FIXED && defined(__aarch64__) && defined(__GNUC__) && !defined(__clang__)
    if(profile)profile=2;
#endif
    do {
        if (!AAC_RENAME(vive_aac_main_apply)((uint8_t *)states,MAX_PREDICTORS*sizeof(*states),
               (uint8_t *)sce->AAC_RENAME(coeffs),sizeof(sce->AAC_RENAME(coeffs)),
               (const uint8_t *)ics->swb_offset,((size_t)ics->num_swb+1)*sizeof(*ics->swb_offset),
               ics->prediction_used,sizeof(ics->prediction_used),ac->oc[1].m4ac.sampling_index,
               ics->window_sequence[0],ics->predictor_initialized,ics->predictor_present,ics->predictor_reset_group,
               band,bin,HAVE_BIGENDIAN,profile,&band,&bin,&enabled,&complete))
            return 0;
        ics->predictor_initialized=1;
        if(!complete){
            predict(&states[bin],&sce->AAC_RENAME(coeffs)[bin],enabled);
            bin++;
        }
    } while(!complete);
    return 1;
}
