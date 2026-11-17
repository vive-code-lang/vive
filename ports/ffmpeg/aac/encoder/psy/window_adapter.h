/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_PSY_WINDOW_ADAPTER_H
#define VIVE_AAC_PSY_WINDOW_ADAPTER_H
#include "vive_aac_psy.h"
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"

typedef struct ViveAACWindow {
    AacPsyChannel *ch;
    FFPsyWindowInfo wi;
} ViveAACWindow;

#define PSY_WINDOW_HOST(name, ...) \
    bool ff_vive_apsyw_##name(__VA_ARGS__); bool ff_vive_apsyw_##name(__VA_ARGS__)
#define PSY_WINDOW_JOB ((ViveAACWindow *)(uintptr_t)job)

PSY_WINDOW_HOST(group, uint64_t job, uint64_t index, uint64_t length)
{
    PSY_WINDOW_JOB->wi.grouping[index] = length;
    return true;
}
PSY_WINDOW_HOST(window, uint64_t job, uint64_t kind, uint64_t previous, uint64_t shape, uint64_t windows)
{
    FFPsyWindowInfo *wi = &PSY_WINDOW_JOB->wi;
    wi->window_type[0] = kind;
    wi->window_type[1] = (int32_t)previous;
    wi->window_shape = shape;
    wi->num_windows = windows;
    return true;
}
PSY_WINDOW_HOST(advance, uint64_t job, uint64_t next, uint64_t grouping, uint64_t attack, uint64_t next_zero)
{
    AacPsyChannel *ch = PSY_WINDOW_JOB->ch;
    ch->next_window_seq = next;
    ch->next_grouping = grouping;
    ch->prev_attack = attack;
    ch->next_attack0_zero = next_zero;
    return true;
}
#undef PSY_WINDOW_HOST
#undef PSY_WINDOW_JOB

static FFPsyWindowInfo psy_lame_window(FFPsyContext *ctx, const float *audio,
                                      const float *la, int channel, int prev_type)
{
    AacPsyContext *pctx = ctx->model_priv_data;
    AacPsyChannel *ch = &pctx->ch[channel];
    ViveAACWindow job = { .ch = ch };
    const float *fir = la ? la + AAC_BLOCK_SIZE_SHORT / 4 - PSY_LAME_FIR_LEN : NULL;
    size_t samples = la ? AAC_BLOCK_SIZE_LONG + PSY_LAME_FIR_LEN : 0;
    av_assert0(vive_aac_psy_window((const uint8_t *)fir, samples * sizeof(*fir),
                                  (uint8_t *)ch->prev_energy_subshort, sizeof(ch->prev_energy_subshort),
                                  !!la, ch->next_window_seq, ch->next_grouping, ch->prev_attack,
                                  ch->next_attack0_zero, av_float2int(ch->attack_threshold),
                                  (uint32_t)prev_type, HAVE_BIGENDIAN, (uintptr_t)&job));
    return job.wi;
}
#endif
