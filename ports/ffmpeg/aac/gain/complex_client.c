/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdio.h>
#include "libavutil/internal.h"
#include "libavcodec/put_bits.h"
#include "libavcodec/aac/aacdec_usac.c"

static void packet(AACDecContext *ac, ChannelElement *ce, int n)
{
    static const uint32_t seeds[] = { 0x80000000, 1, 0x7f800000, 0x7fc12473, 0xff812345 };
    uint8_t wire[4096 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    PutBitContext wr;
    GetBitContext rd;
    AACUsacStereo *us = &ce->us;
    int groups = 1 + n % 8, bands = 1 + n % 14, previous = 1 + (n / 7) % 8;
    int independent = (n / 3) & 1, complex = (n / 5) & 1, all = (n / 9) & 1, start = n % 8;
    init_put_bits(&wr, wire, 4096);
    if (start) put_bits(&wr, start, 0);
    put_bits(&wr, 1, all);
    for (int g = 0; !all && g < groups; g++)
        for (int b = 0; b < bands; b += 2)
            put_bits(&wr, 1, (g + b / 2 + n) % 3 != 0);
    put_bits(&wr, 1, n & 1);
    put_bits(&wr, 1, complex);
    if (!independent) {
        if (complex) put_bits(&wr, 1, (n / 11) & 1);
        put_bits(&wr, 1, (n / 13) & 1);
    }
    for (int g = 0; g < groups; g++)
        for (int b = 0; b < bands; b += 2)
            if (all || (g + b / 2 + n) % 3)
                for (int side = 0; side <= complex; side++) {
                    int symbol = (n + g * 11 + b * 13 + side * 31) % 121;
                    put_bits(&wr, ff_aac_scalefactor_bits[symbol], ff_aac_scalefactor_code[symbol]);
                }
    int count = put_bits_count(&wr);
    flush_put_bits(&wr);
    memset(us, 0x35, sizeof(*us));
    for (int i = 0; i < FF_ARRAY_ELEMS(us->prev_alpha_q_re); i++) {
        us->prev_alpha_q_re[i] = (i % 17 - 8) * 0.1f;
        us->prev_alpha_q_im[i] = (i % 23 - 11) * 0.1f;
        if (i % 9 == 0) {
            uint32_t raw = seeds[(i + n / 11) % FF_ARRAY_ELEMS(seeds)];
            memcpy(&us->prev_alpha_q_re[i], &raw, 4);
            memcpy(&us->prev_alpha_q_im[i], &raw, 4);
        }
    }
    ce->max_sfb_ste = bands;
    ce->ch[0].ics.window_sequence[0] = (n / 17) & 1 ? EIGHT_SHORT_SEQUENCE : ONLY_LONG_SEQUENCE;
    ce->ch[0].ics.window_sequence[1] = (n / 19) & 1 ? EIGHT_SHORT_SEQUENCE : ONLY_LONG_SEQUENCE;
    init_get_bits(&rd, wire, count - FFMIN(n % 16, count - start));
    skip_bits_long(&rd, start);
    feclearexcept(FE_ALL_EXCEPT);
    int ret = decode_usac_stereo_cplx(ac, us, ce, &rd, groups, previous, independent);
    int fields[] = { ret, get_bits_count(&rd), fetestexcept(FE_ALL_EXCEPT),
                     us->pred_dir, us->complex_coef, us->use_prev_frame };
    fwrite(fields, sizeof(fields), 1, stdout);
    fwrite(us->pred_used, sizeof(us->pred_used), 1, stdout);
    fwrite(us->alpha_q_re, sizeof(us->alpha_q_re), 1, stdout);
    fwrite(us->alpha_q_im, sizeof(us->alpha_q_im), 1, stdout);
}

int main(void)
{
    static const int modes[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    AACDecContext *ac = av_mallocz(sizeof(*ac));
    ChannelElement *ce = av_mallocz(sizeof(*ce));
    ff_aacdec_common_init_once();
    for (int i = 0; i < 2048; i++) {
        fesetround(modes[i % 4]);
        packet(ac, ce, i);
    }
    av_free(ce);
    av_free(ac);
    return ferror(stdout);
}
