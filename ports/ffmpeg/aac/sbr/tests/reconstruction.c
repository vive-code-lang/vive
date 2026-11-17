/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/aac.h"
#include "libavcodec/sbr.h"
#include "libavcodec/aacsbr.h"
#include "libavcodec/aacsbrdata.h"
#include "libavcodec/aac/aacdec.h"
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include "libavutil/mem.h"

static int fail, attempt, bindings;
static void aacsbr_func_ptr_init(AACSBRContext *c) { bindings++; }
static void *reserve(size_t n) { return ++attempt == fail ? NULL : av_mallocz(n); }
static int allocate_transform(AVTXContext **ctx, av_tx_fn *tx, enum AVTXType type,
                              int inv, int n, const void *scale, uint64_t flags)
{
    return ++attempt == fail ? AVERROR(EINVAL) : av_tx_init(ctx, tx, type, inv, n, scale, flags);
}
#define av_mallocz reserve
#define av_tx_init allocate_transform
#include "stock_channel.inc"
#include "aac_sbr_channel_adapter.h"
#undef av_tx_init
#undef av_mallocz
#include "stock_reconstruction.inc"
#include "aac_sbr_filterbank_adapter.h"
#include "aac_sbr_energy_adapter.h"

static int init(AACDecContext *ac, ChannelElement *ch[2], int failure)
{
    struct { int status, calls, binds; } event[2] = { 0 };
    for (int side = 0; side < 2; side++) {
        fail = failure; attempt = bindings = 0;
        ch[side] = (ChannelElement *)(uintptr_t)1;
        event[side].status = (side ? AAC_RENAME(ff_aac_sbr_ctx_alloc_init) : stock_alloc)(ac, ch + side, TYPE_CPE);
        event[side].calls = attempt; event[side].binds = bindings;
        if ((ch[side] == (void *)(uintptr_t)1) != (failure == 1))
            return 0;
    }
    if (memcmp(event, event + 1, sizeof(*event))) return 0;
    if (failure == 1) return 1;
    SpectralBandReplication *a = get_sbr(ch[0]), *b = get_sbr(ch[1]);
    return a->id_aac == b->id_aac && a->start == b->start && a->usac == b->usac &&
           a->ready_for_dequant == b->ready_for_dequant && !memcmp(a->kx, b->kx, sizeof(a->kx)) &&
           !memcmp(&a->spectrum_params, &b->spectrum_params, sizeof(a->spectrum_params)) &&
           !memcmp(a->data[0].e_a, b->data[0].e_a, sizeof(a->data[0].e_a)) &&
           a->data[1].synthesis_filterbank_samples_offset == b->data[1].synthesis_filterbank_samples_offset &&
           !!a->mdct == !!b->mdct && !!a->mdct_ana == !!b->mdct_ana;
}

static void close_channels(ChannelElement *ch[2])
{
    stock_close(ch[0]); AAC_RENAME(ff_aac_sbr_ctx_close)(ch[1]);
    av_free(ch[0]); av_free(ch[1]);
}

static uint32_t seed = 0x947a1b2e;
static INTFLOAT signal_sample(unsigned shift)
{
    seed ^= seed << 13; seed ^= seed >> 17; seed ^= seed << 5;
    int32_t v = (int32_t)seed >> shift;
#if USE_FIXED
    return v;
#else
    return v * (1.0f / (1u << 21));
#endif
}
static void configure(SpectralBandReplication *s, unsigned trial)
{
    SBRData *d = &s->data[0];
    int kx = 6 + trial % 12;
    s->kx[0] = kx - trial % 3; s->kx[1] = kx;
    s->m[0] = 14; s->m[1] = 12;
    s->n[0] = 2; s->n[1] = 4; s->n_q = 2; s->num_patches = 2;
    s->patch_num_subbands[0] = 5; s->patch_num_subbands[1] = 5;
    s->patch_start_subband[0] = 0; s->patch_start_subband[1] = 1;
    for (int i = 0; i <= 4; i++) s->f_tablehigh[i] = kx + 3 * i;
    for (int i = 0; i <= 2; i++) s->f_tablelow[i] = s->f_tablenoise[i] = kx + 6 * i;
    d->t_env_num_env_old = 15 + trial % 5;
    d->bs_num_env = 1 + trial % 4; d->bs_num_noise = 2;
    d->bs_add_harmonic_flag = trial & 1; d->e_a[1] = (int)(trial % 4) - 1;
    s->bs_interpol_freq = (trial >> 1) & 1;
    for (int i = 0; i <= d->bs_num_env; i++) {
        d->bs_freq_res[i] = (trial + i) & 1;
        d->t_env[i] = 16 * i / d->bs_num_env;
    }
    d->t_q[1] = 8;
    for (int i = 0; i < 4; i++) d->bs_add_harmonic[i] = (trial >> i) & 1;
    if (trial % 17 == 16) s->f_tablelow[0]++;
}
static const char *compare(const SpectralBandReplication *a, const SpectralBandReplication *b)
{
#define EQ(field) if (memcmp(&a->field, &b->field, sizeof(a->field))) return #field
    EQ(data[0].analysis_filterbank_samples); EQ(data[0].W); EQ(X_low); EQ(X_high); EQ(X[0]);
    EQ(data[0].synthesis_filterbank_samples); EQ(data[0].synthesis_filterbank_samples_offset);
    EQ(e_origmapped); EQ(q_mapped); EQ(s_mapped); EQ(data[0].s_indexmapped); EQ(e_curr);
#undef EQ
    return NULL;
}

int main(void)
{
    static AACDecContext ac;
    const unsigned trials = 72;
    ChannelElement *ch[2];
    av_log_set_level(AV_LOG_QUIET);
    for (int fault = 1; fault <= 3; fault++) {
        if (!init(&ac, ch, fault)) return 1;
        if (fault > 1) close_channels(ch);
    }
    if (!init(&ac, ch, 0)) return 1;
#if USE_FIXED
    FFViveSBRVectorDSP *vector = avpriv_alloc_fixed_dsp(0);
#else
    FFViveSBRVectorDSP *vector = avpriv_float_dsp_alloc(0);
#endif
    DECLARE_ALIGNED(32, static INTFLOAT, input)[1024];
    DECLARE_ALIGNED(32, static INTFLOAT, out)[2][2048];
    for (unsigned trial = 0; trial < trials; trial++) {
        int down = trial & 1, phase = trial & 1, mapping[2];
        SpectralBandReplication *streams[] = { get_sbr(ch[0]), get_sbr(ch[1]) };
        configure(streams[0], trial); configure(streams[1], trial);
        SBRData *reference = &streams[0]->data[0];
        for (int i = 0; i < 1024; i++) input[i] = trial ? signal_sample(10) : 0;
        for (int i = 0; i < 64 * 40 * 2; i++)
            ((INTFLOAT *)streams[0]->X_high)[i] = trial ? signal_sample(8) : 0;
        memcpy(streams[1]->X_high, streams[0]->X_high, sizeof(streams[0]->X_high));
        for (int i = 0; i < 9 * 48; i++) {
#if USE_FIXED
            ((AAC_FLOAT *)reference->env_facs)[i] = av_int2sf((i + trial) * 55, 4);
#else
            ((AAC_FLOAT *)reference->env_facs)[i] = (i + trial) * 0.25f;
#endif
        }
        memcpy(reference->noise_facs, reference->env_facs, sizeof(reference->noise_facs));
        memcpy(streams[1]->data[0].env_facs, reference->env_facs, sizeof(reference->env_facs));
        memcpy(streams[1]->data[0].noise_facs, reference->noise_facs, sizeof(reference->noise_facs));
        for (int side = 0; side < 2; side++) {
            SpectralBandReplication *s = streams[side]; SBRData *d = &s->data[0];
            (side ? sbr_qmf_analysis : stock_analysis)(vector, s->mdct_ana, s->mdct_ana_fn, &s->dsp, input,
                  d->analysis_filterbank_samples, (INTFLOAT *)s->qmf_filter_scratch, d->W, phase);
            (side ? sbr_lf_gen : stock_low)(s, s->X_low, d->W, phase);
            (side ? sbr_hf_gen : stock_high)(&ac, s, s->X_high, s->X_low, s->alpha0, s->alpha1,
                                              d->bw_array, d->t_env, d->bs_num_env);
            (side ? sbr_x_gen : stock_planes)(s, s->X[0], d->Y[0], d->Y[1], s->X_low, 0);
            (side ? sbr_qmf_synthesis : stock_synthesis)(s->mdct, s->mdct_fn, &s->dsp, vector,
                  out[side], s->X[0], s->qmf_filter_scratch, d->synthesis_filterbank_samples,
                  &d->synthesis_filterbank_samples_offset, down);
            mapping[side] = (side ? sbr_mapping : stock_mapping)(&ac, s, d, d->e_a);
            if (!mapping[side])
                (side ? sbr_env_estimate : stock_estimate)(s->e_curr, s->X_high, s, d);
        }
        const char *diff = compare(streams[0], streams[1]);
        if (mapping[0] != mapping[1] || diff || memcmp(out[0], out[1], (2048 >> down) * sizeof(INTFLOAT))) {
            fprintf(stderr, "SBR trial %u differs (%s, map %d/%d)\n", trial, diff ? diff : "output",
                    mapping[0], mapping[1]); return 1;
        }
    }
    av_free(vector); close_channels(ch);
    printf("%u full QMF/envelope histories and 3 allocator failures, fixed=%d\n", trials, USE_FIXED);
    return 0;
}
