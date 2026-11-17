/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdio.h>
#define ff_aac_decode_ics probe_ics
#if AAC_TEST_FIXED
#include "libavcodec/aac/aacdec_fixed.c"
#else
#include "libavcodec/aac/aacdec_float.c"
#endif
#undef ff_aac_decode_ics
#include "libavcodec/put_bits.h"
#include "libavutil/mem.h"

enum { SPECTRUM, COUPLING };
static int refuse_ics, dot_calls, scale_calls, ics_calls, log_errors, custom;
static uint32_t dot_seed, last_factor;
static AACDecContext *decoder;

int probe_ics(AACDecContext *ac, SingleChannelElement *sce, GetBitContext *gb, int common, int scale_flag)
{
    ics_calls++;
    skip_bits_long(gb, 3);
    return refuse_ics;
}

static void observe_log(void *ctx, int level, const char *fmt, va_list ap)
{
    if (level <= AV_LOG_ERROR)
        log_errors++;
}

#if USE_FIXED
static int (*original_dot)(const int32_t *, const int32_t *, int);
static int dot(const int32_t *a, const int32_t *b, int n)
{
    dot_calls++;
    dot_seed = decoder->random_state;
    return custom ? 1 << 20 : original_dot(a, b, n);
}
#else
static float (*original_dot)(const float *, const float *, int);
static void (*original_scale)(float *, const float *, float, int);
static float dot(const float *a, const float *b, int n)
{
    static const uint32_t energy[] = {0x40800000, 0, 0xbf800000, 0x7fc21348, 0x7f800000};
    dot_calls++;
    dot_seed = decoder->random_state;
    return custom ? av_int2float(energy[custom - 1]) : original_dot(a, b, n);
}
static void scale(float *dst, const float *src, float factor, int len)
{
    scale_calls++;
    last_factor = av_float2int(factor);
    original_scale(dst, src, factor, len);
}
#endif

static uint32_t random_word(uint32_t *state)
{
    *state = *state * 1103515245u + 12345u;
    return *state;
}

static void record(int family, unsigned test, int phase, int ret, GetBitContext *gb,
                   const void *payload, size_t bytes)
{
    uint32_t observation[] = {
        family, test, phase, ret, get_bits_count(gb), fetestexcept(FE_ALL_EXCEPT),
        decoder->random_state, dot_calls, dot_seed, scale_calls, last_factor, ics_calls, log_errors
    };
    printf("%d %u %d %zu\n", family, test, phase, sizeof(observation) + bytes);
    fwrite(observation, 1, sizeof(observation), stdout);
    fwrite(payload, 1, bytes, stdout);
}

static void clear_observers(void)
{
    dot_calls = scale_calls = ics_calls = log_errors = 0;
    dot_seed = last_factor = 0;
    feclearexcept(FE_ALL_EXCEPT);
}

static INTFLOAT gain(unsigned n)
{
#if USE_FIXED
    return -(int)(15 + n % 75);
#else
    static const uint32_t raw[] = {
        0x3fa00000, 0xbf400000, 0x80000000, 0, 1, 0x00800000,
        0x7f7fffff, 0x7f800000, 0xff800000, 0x7fc35142, 0x7f823456
    };
    return av_int2float(raw[n % FF_ARRAY_ELEMS(raw)]);
#endif
}

static void spectra(unsigned test, ChannelElement *che)
{
    static const uint16_t offsets[] = {0, 4, 12, 24, 40};
    static const uint8_t books[] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 0, 14, 15};
    uint32_t rng = 51919u + 3 * test;
    DECLARE_ALIGNED(32, uint8_t, packet)[512 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    SingleChannelElement *sce = &che->ch[0];
    IndividualChannelStream *ics = &sce->ics;
    Pulse p = { .num_pulse = 3, .pos = {1, 1, 14}, .amp = {0, 7, 9} };
    *ics = (IndividualChannelStream){ .num_windows = test & 1 ? 8 : 1,
                                     .num_window_groups = test & 1 ? 3 : 1,
                                     .max_sfb = 4, .num_swb = 4, .swb_offset = offsets };
    ics->group_len[0] = test & 1 ? 2 : 1;
    ics->group_len[1] = 3;
    ics->group_len[2] = 3;
    for (int i = 0; i < 4 * ics->num_window_groups; i++) {
        sce->band_type[i] = books[(i + test) % FF_ARRAY_ELEMS(books)];
        sce->AAC_RENAME(sf)[i] = gain(test / 3 + i);
    }
    for (int i = 0; i < 512; i++)
        packet[i] = random_word(&rng) >> 24;
    for (int i = 0; i < 1024; i++)
        sce->AAC_RENAME(coeffs)[i] = (int)(i - 700);
    decoder->random_state = random_word(&rng);
    custom = (test / 4) % 6;
    GetBitContext gb;
    int start = test % 8;
    init_get_bits(&gb, packet, test % 7 ? 4096 : 37 + start);
    skip_bits_long(&gb, start);
    clear_observers();
    int ret = AAC_RENAME(decode_spectrum_and_dequant)(decoder, &gb, test & 1 ? NULL : &p, sce);
    record(SPECTRUM, test, 0, ret, &gb, sce->AAC_RENAME(coeffs), sizeof(sce->AAC_RENAME(coeffs)));
}

/* Decode noise and one valid ESC pair before a forbidden nine-one prefix.
 * Retrying the same tuple must preserve the bit cursor and previous writes. */
static void escaped(ChannelElement *che)
{
    static const uint16_t offsets[] = {0, 4, 8};
    uint8_t wire[AV_INPUT_BUFFER_PADDING_SIZE + 48] = {0};
    PutBitContext pb;
    init_put_bits(&pb, wire, 48);
    int symbol = 0;
    while (!(ff_aac_codebook_vector_idx[10][symbol] & 0x300))
        symbol++;
    put_bits(&pb, ff_aac_spectral_bits[10][0], ff_aac_spectral_codes[10][0]);
    put_bits(&pb, ff_aac_spectral_bits[10][symbol], ff_aac_spectral_codes[10][symbol]);
    put_bits(&pb, ff_aac_codebook_vector_idx[10][symbol] >> 12, 0);
    put_bits(&pb, 10, 0x3fe);
    int count = put_bits_count(&pb);
    flush_put_bits(&pb);
    SingleChannelElement *sce = &che->ch[0];
    sce->ics = (IndividualChannelStream){ .num_windows = 1, .num_window_groups = 1,
                                         .max_sfb = 2, .num_swb = 2, .swb_offset = offsets, .group_len = {1} };
    sce->band_type[0] = NOISE_BT;
    sce->band_type[1] = 11;
    sce->AAC_RENAME(sf)[0] = sce->AAC_RENAME(sf)[1] = gain(0);
    custom = 0;
    GetBitContext gb;
    init_get_bits(&gb, wire, count);
    for (int i = 0; i < 2; i++) {
        clear_observers();
        int ret = AAC_RENAME(decode_spectrum_and_dequant)(decoder, &gb, NULL, sce);
        av_assert0(ret == AVERROR_INVALIDDATA && !get_bits_count(&gb));
        record(SPECTRUM, 1000, i, ret, &gb, sce->AAC_RENAME(coeffs), sizeof(sce->AAC_RENAME(coeffs)));
    }
}

static void coupling(unsigned test, ChannelElement *che)
{
    uint32_t rng = 7721 + 113 * test;
    uint8_t wire[300 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    PutBitContext pb;
    init_put_bits(&pb, wire, 300);
    put_bits(&pb, 1, test & 1);
    put_bits(&pb, 3, test % 5);
    for (int i = 0; i <= test % 5; i++) {
        int pair = (test + i) & 1;
        put_bits(&pb, 1, pair);
        put_bits(&pb, 4, (test + i) % 16);
        if (pair)
            put_bits(&pb, 2, (i + test) & 3);
    }
    put_bits(&pb, 1, (test >> 2) & 1);
    put_bits(&pb, 1, (test >> 3) & 1);
    put_bits(&pb, 2, test & 3);
    while (put_bits_count(&pb) < 2000)
        put_bits(&pb, 8, random_word(&rng) >> 24);
    flush_put_bits(&pb);
    memset(&che->coup, 0x63, sizeof(che->coup));
    SingleChannelElement *sce = &che->ch[0];
    sce->ics.num_window_groups = 2;
    sce->ics.max_sfb = 3;
    for (int i = 0; i < 6; i++)
        sce->band_type[i] = i == 2 ? ZERO_BT : 5;
    refuse_ics = test % 5 ? 0 : test & 1 ? AVERROR(EAGAIN) : 1;
    for (int phase = 0; phase <= (test % 5 == 0); phase++) {
        GetBitContext gb;
        init_get_bits8(&gb, wire, 250);
        clear_observers();
        int ret = AAC_RENAME(decode_cce)(decoder, &gb, che);
        record(COUPLING, test, phase, ret, &gb, &che->coup, sizeof(che->coup));
        refuse_ics = 0;
    }
}

int main(void)
{
    const AVCodec *codec = avcodec_find_decoder_by_name(USE_FIXED ? "aac_fixed" : "aac");
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    ChannelElement *che = av_mallocz(sizeof(*che));
    av_log_set_callback(observe_log);
    if (!ctx || !che || avcodec_open2(ctx, codec, NULL) < 0)
        return 1;
    decoder = ctx->priv_data;
#if USE_FIXED
    original_dot = decoder->fdsp->scalarproduct_fixed;
    decoder->fdsp->scalarproduct_fixed = dot;
#else
    original_dot = decoder->fdsp->scalarproduct_float;
    decoder->fdsp->scalarproduct_float = dot;
    original_scale = decoder->fdsp->vector_fmul_scalar;
    decoder->fdsp->vector_fmul_scalar = scale;
#endif
    static const int rounds[] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
    for (int r = 0; r < 4; r++) {
        if (fesetround(rounds[r]))
            return 1;
        for (unsigned i = 0; i < 165; i++)
            spectra(r * 165 + i, che);
        for (unsigned i = 0; i < 60; i++)
            coupling(r * 60 + i, che);
    }
    escaped(che);
    av_free(che);
    avcodec_free_context(&ctx);
    return 0;
}
