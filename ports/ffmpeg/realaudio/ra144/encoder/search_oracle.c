/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <fenv.h>
#include <math.h>
#include <stdio.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#define ff_ra_144_encoder private_stock_ra_144_encoder
#include "libavcodec/ra144enc.c"
#include "libavutil/intreadwrite.h"

bool vive_ra144_search(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                       uint64_t, uint8_t *, size_t, uint64_t,
                       uint64_t *, uint64_t *, uint64_t *, uint64_t *);

/* The forward and reversed vectors sit equally far from this target. */
static void ra144_bisector(int16_t adapt[148], int16_t pcm[40],
                           const int8_t code[40])
{
    double norm2 = 0;
    memset(adapt, 0, 148 * sizeof(*adapt));
    for (int i = 0; i < 40; i++)
        norm2 += code[i] * code[i];
    double norm = sqrt(norm2);
    for (int i = 0; i < 40; i++) {
        adapt[i] = 9 * code[i];
        adapt[80 + i] = 9 * code[39-i];
        pcm[i] = llround(16000 * (code[i] / norm + code[39-i] / norm));
    }
}

static int compare(const int8_t *entry, int mode, int perturb)
{
    RA144Context stock = {0};
    AVCodecContext ctx = {0};
    int16_t pcm[40], coefs[10] = {0};
    uint8_t state[444] = {0}, data[80], taps[20] = {0}, scratch[1200], packet[4];
    stock.avctx = &ctx;
    ff_audiodsp_init(&stock.adsp);
    fesetround(FE_TONEAREST);
    ra144_bisector(stock.adapt_cb, pcm, entry);
    pcm[0] += perturb;
    for (int i = 0; i < 148; i++) AV_WL16(state + 48 + 2*i, stock.adapt_cb[i]);
    for (int i = 0; i < 40; i++) AV_WL16(data + 2*i, pcm[i]);

    PutBitContext writer;
    init_put_bits(&writer, packet, sizeof(packet));
    if (fesetround(mode)) return 1;
    feclearexcept(FE_ALL_EXCEPT);
    ra144_encode_subblock(&stock, pcm, coefs, 8192, &writer);
    int expected_flags = fetestexcept(FE_ALL_EXCEPT);
    flush_put_bits(&writer);
    feclearexcept(FE_ALL_EXCEPT);
    uint64_t lag, gain, fixed1, fixed2;
    if (!vive_ra144_search(state, sizeof(state), data, sizeof(data), taps, sizeof(taps),
                           8192, scratch, sizeof(scratch), 0, &lag, &gain, &fixed1, &fixed2))
        return 1;
    uint64_t bits = (lag << 25) | (gain << 17) | (fixed1 << 10) | (fixed2 << 3);
    return bits != AV_RB32(packet) || expected_flags != fetestexcept(FE_ALL_EXCEPT);
}

int main(void)
{
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    int differences = 0;
    for (unsigned mode = 0; mode < 4; mode++)
        for (int entry = 0; entry < 128; entry++)
            for (int delta = -1; delta <= 1; delta++)
                differences += compare(ff_cb1_vects[entry], modes[mode], delta);
    printf("1536 near-tie searches, %d differing codewords or exception flags\n", differences);
    return !!differences;
}
