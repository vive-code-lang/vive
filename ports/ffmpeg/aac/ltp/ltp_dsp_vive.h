/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_ltp.h"

#if USE_FIXED
#define LTP_ABI(name) ff_aac_fixed_ltp_ ## name
#else
#define LTP_ABI(name) ff_aac_float_ltp_ ## name
#endif

typedef struct AAC_RENAME(LTPChannel) {
    AACDecContext *ac;
    SingleChannelElement *sce;
} AAC_RENAME(LTPChannel);

bool LTP_ABI(transform)(uint64_t ref, uint8_t *prediction, size_t size, const uint8_t *time, size_t length)
{
    AACDecContext *ac = ((AAC_RENAME(LTPChannel) *)(uintptr_t)ref)->ac;
    ac->mdct_ltp_fn(ac->mdct_ltp, prediction, (void *)time, sizeof(INTFLOAT));
    return true;
}

bool LTP_ABI(shape)(uint64_t ref, uint8_t *prediction, size_t size)
{
    AAC_RENAME(LTPChannel) *c = (AAC_RENAME(LTPChannel) *)(uintptr_t)ref;
    c->ac->dsp.apply_tns(prediction, &c->sce->tns, &c->sce->ics, 0);
    return true;
}
#undef LTP_ABI

static void AAC_RENAME(apply_ltp)(AACDecContext *ac, SingleChannelElement *sce)
{
    AAC_RENAME(LTPChannel) channel = { ac, sce };
    IndividualChannelStream *ics = &sce->ics;
    const int current = ics->use_kb_window[0], previous = ics->use_kb_window[1];
    const INTFLOAT *long_win[] = { AAC_RENAME2(sine_1024), AAC_RENAME2(aac_kbd_long_1024) };
    const INTFLOAT *short_win[] = { AAC_RENAME2(sine_128), AAC_RENAME2(aac_kbd_short_128) };
    uint32_t coefficient;
    memcpy(&coefficient, &ics->ltp.AAC_RENAME(coef), sizeof(coefficient));
#define LTP_VIEW(field) (uint8_t *)(field), sizeof(field)
    AAC_RENAME(vive_aac_ltp_channel)((uintptr_t)&channel, LTP_VIEW(sce->AAC_RENAME(ltp_state)),
            (uint8_t *)sce->AAC_RENAME(output), 2048 * sizeof(INTFLOAT), LTP_VIEW(ac->AAC_RENAME(buf_mdct)),
            LTP_VIEW(sce->AAC_RENAME(coeffs)), (const uint8_t *)long_win[previous], 1024 * sizeof(INTFLOAT),
            (const uint8_t *)short_win[previous], 128 * sizeof(INTFLOAT),
            (const uint8_t *)long_win[current], 1024 * sizeof(INTFLOAT),
            (const uint8_t *)short_win[current], 128 * sizeof(INTFLOAT), LTP_VIEW(ics->ltp.used),
            (const uint8_t *)ics->swb_offset, (ics->num_swb + 1) * sizeof(*ics->swb_offset),
            ics->window_sequence[0], ics->ltp.lag, coefficient, ics->max_sfb, sce->tns.present, HAVE_BIGENDIAN);
#undef LTP_VIEW
}

static void AAC_RENAME(update_ltp)(AACDecContext *ac, SingleChannelElement *sce)
{
    IndividualChannelStream *ics = &sce->ics;
    int kbd = ics->use_kb_window[0];
    const INTFLOAT *lw = kbd ? AAC_RENAME2(aac_kbd_long_1024) : AAC_RENAME2(sine_1024);
    const INTFLOAT *sw = kbd ? AAC_RENAME2(aac_kbd_short_128) : AAC_RENAME2(sine_128);
    AAC_RENAME(vive_aac_ltp_update)((const uint8_t *)sce->AAC_RENAME(saved), sizeof(sce->AAC_RENAME(saved)),
            (const uint8_t *)ac->AAC_RENAME(buf_mdct), sizeof(ac->AAC_RENAME(buf_mdct)),
            (const uint8_t *)lw, 1024 * sizeof(INTFLOAT), (const uint8_t *)sw, 128 * sizeof(INTFLOAT),
            (const uint8_t *)sce->AAC_RENAME(output), 1024 * sizeof(INTFLOAT), ics->window_sequence[0],
            (uint8_t *)sce->AAC_RENAME(ltp_state), sizeof(sce->AAC_RENAME(ltp_state)),
            (uint8_t *)sce->AAC_RENAME(coeffs), sizeof(sce->AAC_RENAME(coeffs)), HAVE_BIGENDIAN);
}
