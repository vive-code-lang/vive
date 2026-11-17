/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/aac/aacdec.h"
#include "libavcodec/aactab.h"
#include "libavutil/mem.h"

static int temporal_noise(int fixed)
{
    const AVCodec *codec = avcodec_find_decoder_by_name(fixed ? "aac_fixed" : "aac");
    AVCodecContext *avctx = avcodec_alloc_context3(codec);
    if (avcodec_open2(avctx, codec, NULL) < 0) return 2;
    AACDecContext *ac = avctx->priv_data;
    static const int rounding[] = { FE_TONEAREST, FE_TOWARDZERO, FE_DOWNWARD, FE_UPWARD };
    uint32_t random = 11;
    for (int round = 0; round < (fixed ? 1 : 4); round++) {
        if (fesetround(rounding[round])) return 2;
        for (int c = 0; c < 96; c++) {
            IndividualChannelStream ics = { 0 };
            TemporalNoiseShaping tns = { 0 };
            uint32_t spectrum[1024];
            uint16_t offsets[9];
            int decode = !!(c & 2);
            ics.num_windows = decode && (c & 1) ? 8 : 1;
            ics.num_swb = 8;
            ics.tns_max_bands = c % 9;
            ics.max_sfb = 8 - (c % 3);
            for (int b = 0; b <= 8; b++) offsets[b] = b * (1024 / ics.num_windows / 8);
            ics.swb_offset = offsets;
            for (int w = 0; w < ics.num_windows; w++) {
                tns.n_filt[w] = (w + c) % (ics.num_windows == 8 ? 2 : 4);
                for (int f = 0; f < tns.n_filt[w]; f++) {
                    tns.order[w][f] = (17 * w + f + c) % (ics.num_windows == 8 ? 8 : 21);
                    tns.direction[w][f] = (w ^ f ^ c) & 1;
                    tns.length[w][f] = (w + 3 * f + c) % 11;
                    for (int i = 0; i < tns.order[w][f]; i++) {
                        random = random * 1664525u + 1013904223u;
                        int table = (c + w + f) & 3;
                        unsigned width = 3 + (table & 1) - (table >> 1);
                        float reflection = ff_tns_tmp2_map[table][random >> (32 - width)];
                        if (fixed) tns.coef_fixed[w][f][i] = (int32_t)(reflection * 2147483648.0 + 0.5);
                        else tns.coef[w][f][i] = reflection;
                    }
                }
            }
            for (int i = 0; i < 1024; i++) {
                random = random * 1664525u + 1013904223u;
                int32_t k = (int32_t)(random & 0xffffff) - 0x800000;
                if (fixed) spectrum[i] = k;
                else {
                    float x = (float)k / 3037711.0f;
                    memcpy(&spectrum[i], &x, sizeof(x));
                    if (c % 17 == 0 && i % 23 == 0)
                        spectrum[i] = (i & 1) ? 0xffc50144u : 0x7f800000u;
                }
            }
            ac->dsp.apply_tns(spectrum, &tns, &ics, decode);
            fwrite(spectrum, 1, sizeof(spectrum), stdout);
        }
    }
    fesetround(FE_TONEAREST);
    avcodec_free_context(&avctx);
    return ferror(stdout);
}

static void seed_signal(void *target, size_t count, int fixed, unsigned *seed)
{
    for (size_t i = 0; i < count; i++) {
        *seed = *seed * 1664525u + 1013904223u;
        int32_t raw = (int32_t)(*seed & 0x3ffffff) - 0x2000000;
        float scaled = (float)raw / 33554432.0f;
        memcpy((uint8_t *)target + 4*i, fixed ? (void *)&raw : (void *)&scaled, 4);
    }
}

static int long_prediction(int fixed)
{
    const AVCodec *codec = avcodec_find_decoder_by_name(fixed ? "aac_fixed" : "aac");
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    if (avcodec_open2(ctx, codec, NULL) < 0) return 2;
    AACDecContext *ac = ctx->priv_data;
    SingleChannelElement *ch = av_mallocz(sizeof(*ch));
    uint32_t *time = av_mallocz(2048 * sizeof(*time));
    if (!ch || !time) return 2;
    ch->output = (float *)time;
    const uint16_t offsets[] = {0, 8, 32, 80, 160, 320, 512, 768, 1024};
    ch->ics.swb_offset = offsets;
    ch->ics.num_windows = ch->ics.num_window_groups = 1;
    ch->ics.num_swb = ch->ics.max_sfb = ch->ics.tns_max_bands = 8;
    const int lags[] = { 0, 63, 1023, 1024, 1984, 2047 };
    unsigned seed = 17;
    for (int i = 0; i < 96; i++) {
        ch->ics.ltp.lag = lags[i % 6];
        ch->ics.window_sequence[0] = i % 4;
        ch->ics.use_kb_window[0] = (i >> 2) & 1;
        ch->ics.use_kb_window[1] = (i >> 3) & 1;
        for (int band = 0; band < 8; band++) ch->ics.ltp.used[band] = (i + 3 * band) % 5 != 0;
        ch->tns.present = !!(i & 1);
        ch->tns.n_filt[0] = 1; ch->tns.order[0][0] = 4;
        ch->tns.length[0][0] = 8; ch->tns.direction[0][0] = i & 1;
        for (int j = 0; j < 4; j++) {
            if (fixed) ch->tns.coef_fixed[0][0][j] = 0x3400000u * (j - 2);
            else ch->tns.coef[0][0][j] = 0.03743f * (j - 2);
        }
        if (fixed) ch->ics.ltp.coef_fixed = 932412123;
        else ch->ics.ltp.coef = 0.91130453f;
        seed_signal(ch->ltp_state, sizeof(ch->ltp_state) / 4, fixed, &seed);
        seed_signal(ch->coeffs, sizeof(ch->coeffs) / 4, fixed, &seed);
        seed_signal(ch->saved, sizeof(ch->saved) / 4, fixed, &seed);
        seed_signal(time, 2048, fixed, &seed);
        seed_signal(ac->buf_mdct, sizeof(ac->buf_mdct) / 4, fixed, &seed);
        ac->dsp.apply_ltp(ac, ch);
        fwrite(time, 4, 2048, stdout); fwrite(ch->coeffs, 1, sizeof(ch->coeffs), stdout);
        fwrite(ac->buf_mdct, 1, sizeof(ac->buf_mdct), stdout);
        ac->dsp.update_ltp(ac, ch);
        fwrite(ch->ltp_state, 1, sizeof(ch->ltp_state), stdout);
        fwrite(ch->coeffs, 1, sizeof(ch->coeffs), stdout);
    }
    av_free(time); av_free(ch); avcodec_free_context(&ctx);
    return ferror(stdout);
}

static int main_prediction(int fixed)
{
    const AVCodec *codec = avcodec_find_decoder_by_name(fixed ? "aac_fixed" : "aac");
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    if (avcodec_open2(ctx, codec, NULL) < 0) return 2;
    AACDecContext *ac = ctx->priv_data;
    SingleChannelElement *ch = av_mallocz(sizeof(*ch));
    size_t bytes = MAX_PREDICTORS * (fixed ? 64 : 32);
    void *states = av_mallocz(bytes);
    if (!ch || !states) return 2;
    ch->predictor_state = states;
    const int rounding[] = { FE_TONEAREST, FE_TOWARDZERO, FE_DOWNWARD, FE_UPWARD };
    unsigned random = 59;
    for (int round = 0; round < (fixed ? 1 : 4); round++) {
        if (fesetround(rounding[round])) return 2;
        for (int sr = 0; sr < 13; sr++) {
            ac->oc[1].m4ac.sampling_index = sr;
            ch->ics.swb_offset = ff_swb_offset_1024[sr];
            ch->ics.num_swb = ff_aac_num_swb_1024[sr];
            ch->ics.predictor_initialized = 0;
            memset(states, 0x23, bytes);
            for (int cycle = 0; cycle < 8; cycle++) {
                ch->ics.window_sequence[0] = cycle == 6 ? EIGHT_SHORT_SEQUENCE : ONLY_LONG_SEQUENCE;
                ch->ics.predictor_reset_group = cycle % 3 ? 0 : 1 + (sr + cycle) % 30;
                ch->ics.predictor_present = cycle != 4;
                for (int b = 0; b < ch->ics.num_swb; b++) ch->ics.prediction_used[b] = (sr + b + cycle) % 4;
                seed_signal(ch->coeffs, sizeof(ch->coeffs) / 4, fixed, &random);
                ac->dsp.apply_prediction(ac, ch);
                fwrite(ch->coeffs, 1, sizeof(ch->coeffs), stdout);
                fwrite(states, 1, bytes, stdout);
            }
        }
    }
    fesetround(FE_TONEAREST);
    av_free(states); av_free(ch); avcodec_free_context(&ctx);
    return ferror(stdout);
}

static int stereo(int fixed)
{
    const AVCodec *codec = avcodec_find_decoder_by_name(fixed ? "aac_fixed" : "aac");
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    if (avcodec_open2(ctx, codec, NULL) < 0) return 2;
    AACDecContext *ac = ctx->priv_data;
    ChannelElement *ce = av_mallocz(sizeof(*ce));
    if (!ce) return 2;
    const uint16_t offsets[] = {0, 16, 32, 48, 64, 96, 128};
    const int rounding[] = { FE_TONEAREST, FE_TOWARDZERO, FE_DOWNWARD, FE_UPWARD };
    unsigned random = 3773;
    for (int round = 0; round < (fixed ? 1 : 4); round++) {
        if (fesetround(rounding[round])) return 2;
        for (int c = 0; c < 48; c++) {
            unsigned groups = 1 + c % 3;
            for (int side = 0; side < 2; side++) {
                SingleChannelElement *ch = &ce->ch[side];
                ch->ics.swb_offset = offsets;
                ch->ics.num_swb = ch->ics.max_sfb = ce->max_sfb_ste = 6;
                ch->ics.num_window_groups = groups;
                for (int g = 0; g < groups; g++) ch->ics.group_len[g] = 1 + (c + g) % 2;
                seed_signal(ch->coeffs, sizeof(ch->coeffs) / 4, fixed, &random);
                for (unsigned j = 0; j < groups * 6; j++) {
                    ce->ms_mask[j] = (j ^ c) & 1;
                    ch->band_type[j] = (11 + 3 * side + j + c) % 16;
                    if (fixed) ch->sf_fixed[j] = j % 5 ? (int)(43 * (j + c) % 137) - 68 : 255;
                    else ch->sf[j] = (float)(j + 1) / 13.0f;
                }
                if (!fixed) {
                    for (int n = 0; n < 1024; n += 13) {
                        uint32_t bits = n & 1 ? (side ? 0x7fc12345 : 0xffc23456) : 0x7f800000;
                        memcpy(ch->coeffs + n, &bits, sizeof(bits));
                    }
                }
            }
            ac->dsp.apply_mid_side_stereo(ac, ce);
            fwrite(ce->ch[0].coeffs, 1, sizeof(ce->ch[0].coeffs), stdout);
            fwrite(ce->ch[1].coeffs, 1, sizeof(ce->ch[1].coeffs), stdout);
            ac->dsp.apply_intensity_stereo(ac, ce, c % 3);
            fwrite(ce->ch[1].coeffs, 1, sizeof(ce->ch[1].coeffs), stdout);
        }
    }
    fesetround(FE_TONEAREST);
    av_free(ce); avcodec_free_context(&ctx);
    return ferror(stdout);
}

static int coupling(int fixed)
{
    const AVCodec *codec = avcodec_find_decoder_by_name(fixed ? "aac_fixed" : "aac");
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    if (avcodec_open2(ctx, codec, NULL) < 0) return 2;
    AACDecContext *ac = ctx->priv_data;
    ChannelElement *source = av_mallocz(sizeof(*source));
    SingleChannelElement *target = av_mallocz(sizeof(*target));
    float *original = av_malloc(2048 * sizeof(*original));
    float *mixed = av_malloc(2048 * sizeof(*mixed));
    if (!source || !target || !original || !mixed) return 2;
    target->output = mixed;
    source->ch[0].output = original;
    IndividualChannelStream *ics = &source->ch[0].ics;
    const uint16_t offsets[] = { 0, 4, 16, 32, 60, 96, 128 };
    const float levels[] = { -1255.75f, -1024, -993.5f, -776, -775.25f, 0, 775, 776.75f, 997, 1024, 1116, 1256 };
    ics->num_swb = ics->max_sfb = 6; ics->swb_offset = offsets;
    unsigned random = 1746;
    for (int c = 0; c < 96; c++) {
        ics->num_window_groups = 1 + c % 3;
        ac->oc[1].m4ac.sbr = c % 3 - 1;
        ac->oc[1].m4ac.object_type = c % 11 ? AOT_AAC_LC : AOT_AAC_LTP;
        for (int g = 0; g < ics->num_window_groups; g++) {
            ics->group_len[g] = 1 + (g + c) % 2;
            for (int b = 0; b < 6; b++) {
                int k = g * 6 + b;
                source->ch[0].band_type[k] = (c + b) % 4;
                source->coup.gain[0][k] = fixed ? levels[(c + k) % 12] : (float)(c - k) / 29.0f;
            }
        }
        seed_signal(target->coeffs, 1024, fixed, &random);
        seed_signal(source->ch[0].coeffs, 1024, fixed, &random);
        seed_signal(original, 2048, fixed, &random);
        seed_signal(mixed, 2048, fixed, &random);
        if (!fixed && c % 3 == 0) {
            for (int j = 0; j < 1024; j += 17) {
                uint32_t a = 0x7fc12345, b = 0xffc678ab;
                memcpy(target->coeffs + j, &a, 4); memcpy(source->ch[0].coeffs + j, &b, 4);
                memcpy(mixed + j, &a, 4); memcpy(original + j, &b, 4);
            }
        }
        ac->dsp.apply_dependent_coupling(ac, target, source, 0);
        ac->dsp.apply_independent_coupling(ac, target, source, 0);
        fwrite(target->coeffs, 1, sizeof(target->coeffs), stdout);
        fwrite(mixed, sizeof(*mixed), 2048, stdout);
    }
    av_free(mixed); av_free(original); av_free(target); av_free(source); avcodec_free_context(&ctx);
    return ferror(stdout);
}

static void trace_log(void *context, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_WARNING) vfprintf(stderr, fmt, args);
}

int main(int argc, char **argv)
{
    if (argc != 2) return 2;
    av_log_set_callback(trace_log);
    int (*run)(int) = !strcmp(argv[1], "tns") ? temporal_noise :
                       !strcmp(argv[1], "ltp") ? long_prediction :
                       !strcmp(argv[1], "main") ? main_prediction :
                       !strcmp(argv[1], "stereo") ? stereo : coupling;
    return run(0) || run(1);
}
