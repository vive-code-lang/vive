/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavcodec/mlpdsp.h"
#include "libavutil/cpu.h"
#include "libavutil/intreadwrite.h"
#include "vive_mlp_decode.h"

bool vive_mlp_filter(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_mlp_rematrix(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                       const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t, uint64_t);

enum { N = MAX_BLOCKSIZE, C = MAX_CHANNELS };
static _Alignas(32) int32_t samples[N][C];
static uint8_t wire[sizeof(samples)];
static uint32_t rng;

static int32_t field(unsigned bits)
{
    rng = rng * UINT32_C(1664525) + UINT32_C(1013904223);
    return (int32_t)(rng >> (32 - bits)) - (1 << (bits - 1));
}

static void require(int equal, const char *operation, int a, int b, int c)
{
    if (!equal) {
        fprintf(stderr, "%s differs at (%d, %d, %d)\n", operation, a, b, c);
        exit(1);
    }
}

static void fill(int bits)
{
    for (int i = 0; i < N; ++i)
        for (int ch = 0; ch < C; ++ch) {
            samples[i][ch] = field(bits);
            AV_WL32(wire + (i*C + ch)*4, samples[i][ch]);
        }
}

static void compare_samples(const char *op, int a, int b)
{
    for (int i = 0; i < N; ++i)
        for (int ch = 0; ch < C; ++ch)
            require(AV_RL32(wire + (i*C + ch)*4) == (uint32_t)samples[i][ch], op, a, b, i*C + ch);
}

static int filters(MLPDSPContext *dsp)
{
    static const int blocks[] = { 8, 9, 40, N };
    int cases = 0;
    for (int fir = 0; fir <= MAX_FIR_ORDER; ++fir)
        for (int iir = 0; iir <= MAX_IIR_ORDER; ++iir) {
            if (fir + iir > MAX_FIR_ORDER) continue;
            int32_t coeff[2][MAX_FIR_ORDER] = {0};
            int32_t history[2][MAX_FIR_ORDER] = {0};
            uint8_t record[128] = {0};
            int shift = (fir*5 + iir*11) & 15, quant = (fir + 3*iir) & 15;
            int channel = (fir + 2*iir) % C;
            record[0] = fir; record[1] = iir; record[2] = record[3] = shift;
            for (int bank = 0; bank < 2; ++bank)
                for (int j = 0; j < (bank ? MAX_IIR_ORDER : MAX_FIR_ORDER); ++j) {
                    /* Decaying signed taps and 24-bit history exercise wide dot products. */
                    int tap = (1 << shift) >> (j + 1);
                    coeff[bank][j] = (bank ^ (j & 1)) ? -tap : tap;
                    history[bank][j] = field(24);
                    AV_WL32(record + 12 + 32*bank + 4*j, coeff[bank][j]);
                    AV_WL32(record + 76 + 32*bank + 4*j, history[bank][j]);
                }
            for (size_t k = 0; k < sizeof(blocks)/sizeof(*blocks); ++k) {
                int n = blocks[k];
                int32_t state[2][N + MAX_FIR_ORDER];
                for (int bank = 0; bank < 2; ++bank)
                    memcpy(state[bank] + N, history[bank], sizeof(history[bank]));
                fill(18);
                dsp->mlp_filter_channel(state[0] + N, coeff[0], fir, iir, shift,
                                        -(1 << quant), n, &samples[0][channel]);
                require(vive_mlp_filter(wire, n*C*4, record, sizeof(record), n, channel, quant),
                        "checked filter", fir, iir, n);
                compare_samples("filter PCM", fir, iir);
                for (int bank = 0; bank < 2; ++bank) {
                    memcpy(history[bank], state[bank] + N - n, sizeof(history[bank]));
                    for (int j = 0; j < (bank ? MAX_IIR_ORDER : MAX_FIR_ORDER); ++j)
                        require(AV_RL32(record + 76 + 32*bank + 4*j) == (uint32_t)history[bank][j],
                                bank ? "IIR history" : "FIR history", fir, iir, j);
                }
                ++cases;
            }
        }
    return cases;
}

/* A rejected or replayed packet can leave a zero-length block. Compare that
   call with one real sample. The decoder saves history at firbuf-blocksize,
   so a write immediately before firbuf is discarded when blocksize is zero. */
static int zero_filter(MLPDSPContext *dsp)
{
    int32_t coeff[2][MAX_FIR_ORDER] = { { 8 }, { 4 } };
    int32_t results[2];
    for (int count = 0; count <= 1; ++count) {
        int32_t state[2][N + MAX_FIR_ORDER] = { { 0 } };
        int32_t pcm[2][C] = { { 0 } };
        state[0][N] = 300;
        state[1][N] = -21;
        pcm[0][2] = 111;
        dsp->mlp_filter_channel(state[0]+N, coeff[0], 1, 1, 3, -16, count, &pcm[0][2]);
        results[count] = pcm[0][2];
        require(state[0][N] == 300 && state[1][N] == -21 && pcm[1][2] == 0,
                "zero-filter extent", count, 0, 0);
        if (pcm[0][2] != 111)
            require(state[0][N-1] == 400 && state[1][N-1] == 111,
                    "zero-filter scratch", count, 0, 0);
    }
    require(results[1] == 400 && (results[0] == 111 || results[0] == results[1]),
            "empty versus one-sample filter", results[0], results[1], 0);
    return results[0] != 111;
}

static int matrices(MLPDSPContext *dsp)
{
    _Alignas(32) int32_t coeff[C];
    uint8_t encoded[C*4], bypass[N][C];
    int8_t noise[MAX_BLOCKSIZE_POW2];
    int cases = 0;
    for (int i = 0; i < MAX_BLOCKSIZE_POW2; ++i) noise[i] = field(8);
    for (int i = 0; i < N; ++i)
        for (int m = 0; m < C; ++m) bypass[i][m] = field(8) & 1;
    for (int channels = 1; channels <= C; ++channels)
        for (int power = 64; power <= MAX_BLOCKSIZE_POW2; power *= 2) {
            int n = 5*power/8;
            fill(24);
            /* The destination of one primitive is a source for the next. */
            for (int mat = 0; mat < C; ++mat) {
                int shift = mat ? 2*mat+1 : 0, dest = (3*mat) % channels, quant = (channels+mat)&15;
                for (int j = 0; j < C; ++j) {
                    coeff[j] = j < channels && (mat & 1 || j == dest) ? field(15) : 0;
                    AV_WL32(encoded + 4*j, coeff[j]);
                }
                dsp->mlp_rematrix_channel(samples[0], coeff, &bypass[0][mat], noise, C-mat, dest,
                                          n, channels-1, shift, power, -(1 << quant));
                require(vive_mlp_rematrix(wire, n*C*4, encoded, sizeof(encoded),
                                          bypass[0], n*C, (const uint8_t *)noise, power,
                                          n, mat, dest, channels-1, shift, power, quant, C),
                        "checked matrix", channels, mat, n);
                compare_samples("rematrix PCM", channels, mat);
                ++cases;
            }
        }
    return cases;
}

static int packets(MLPDSPContext *dsp)
{
    _Alignas(32) uint8_t reference[N*C*4+32], output[sizeof(reference)];
    uint8_t assign[C]; int8_t shifts[C];
    int cases = 0;
    for (int channels = 1; channels <= C; ++channels)
        for (int pattern = 0; pattern < 3; ++pattern)
            for (int wide = 0; wide <= 1; ++wide) {
                uint32_t check = UINT32_C(0x90a5b73d);
                int width = wide ? 4 : 2;
                for (int ch = 0; ch < channels; ++ch) {
                    assign[ch] = pattern == 2 ? channels-1-ch : (ch+pattern)%channels;
                    shifts[ch] = pattern ? (3*ch+pattern)&7 : 0;
                }
                for (int n = 8; n <= N; n *= 5) {
                    fill(24);
                    for (int i = 0; i < n; ++i)
                        for (int ch = 0; ch < channels; ++ch) {
                            samples[i][ch] >>= shifts[ch];
                            AV_WL32(wire + 4*(i*C+ch), samples[i][ch]);
                        }
                    memset(reference, 0xa5, sizeof(reference));
                    uint32_t next = dsp->mlp_select_pack_output(assign, shifts, channels-1, wide)(
                        check, n, samples, reference, assign, shifts, channels-1, wide);
                    for (int big = 0; big <= 1; ++big) {
                        uint64_t sum;
                        memset(output, 0xa5, sizeof(output));
                        require(vive_mlp_pack(wire,n*C*4,output,sizeof(output),assign,channels,
                                             (const uint8_t *)shifts,channels,n,channels,check,wide,big,&sum)
                                && sum == next, "packing checksum", channels, pattern, wide);
                        for (size_t j = 0; j < sizeof(output); ++j) {
                            size_t k = j < (size_t)n*channels*width && big != HAVE_BIGENDIAN ?
                                       j ^ (width-1) : j;
                            require(output[j] == reference[k], "packed PCM", channels, pattern, (int)j);
                        }
                        ++cases;
                    }
                    check = next;
                }
            }
    return cases;
}

/* A topology change can leave weights from a preceding, wider matrix. */
static int retained_weights(MLPDSPContext *dsp)
{
    int reads_tail = -1;
    for (int n = 2; n <= 5; n += 3)
        for (int shift = 0; shift <= 1; ++shift) {
            _Alignas(32) int32_t coeff[C] = {16384};
            uint8_t bypass[C] = {0};
            int8_t noise[64] = {0};
            memset(samples, 0, sizeof(samples));
            samples[0][0] = 2;
            samples[0][n] = 8;
            coeff[n] = 8192;
            dsp->mlp_rematrix_channel(samples[0], coeff, bypass, noise, 1, 0, 1, n-1, shift, 64, -1);
            int value = samples[0][0];
            require(value == 2 || value == 6, "retained matrix weight", n, shift, value);
            if (reads_tail >= 0) require(reads_tail == (value == 6), "retained width", n, shift, value);
            reads_tail = value == 6;
        }
    return reads_tail;
}

int main(void)
{
    int flags = av_get_cpu_flags();
    struct { const char *name; int flags; } modes[] = {
        {"scalar", 0},
#if ARCH_X86
        {"mmx", flags & AV_CPU_FLAG_MMX},
        {"no-avx2", flags & ~(AV_CPU_FLAG_AVX2 | AV_CPU_FLAG_BMI2)},
#endif
        {"native", flags},
    };
    MLPDSPContext scalar, prior;
    for (size_t i = 0; i < sizeof(modes)/sizeof(*modes); ++i) {
        MLPDSPContext dsp;
        av_force_cpu_flags(modes[i].flags); ff_mlpdsp_init(&dsp);
        if (!i) scalar = prior = dsp;
        rng = UINT32_C(0x719358cd);
        int f = filters(&dsp), m = matrices(&dsp), p = packets(&dsp);
        printf("%s: %d filter blocks, %d matrices, %d packed blocks, zero-filter writes=%d, "
               "retained weight read=%d; non-scalar filter/matrix/pack=%d/%d/%d, matrix changed=%d\n",
               modes[i].name, f, m, p, zero_filter(&dsp), retained_weights(&dsp),
               dsp.mlp_filter_channel != scalar.mlp_filter_channel,
               dsp.mlp_rematrix_channel != scalar.mlp_rematrix_channel,
               dsp.mlp_select_pack_output != scalar.mlp_select_pack_output,
               dsp.mlp_rematrix_channel != prior.mlp_rematrix_channel);
        prior = dsp;
    }
    return 0;
}
