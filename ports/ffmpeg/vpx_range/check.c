/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdint.h>
#include <stdio.h>
#include "libavcodec/vpx_rac.h"

static void observe(VPXRangeCoder *c, const uint8_t *start, int value)
{
    const uint32_t fields[] = {value, c->high, c->bits, c->code_word,
                               c->buffer-start, c->end-start, c->end_reached};
    fwrite(fields, sizeof(*fields), sizeof(fields)/sizeof(*fields), stdout);
}

int main(void)
{
    uint8_t bytes[100];
    const int lengths[] = {-2, 0, 1, 2, 3, 4, 7, 16, 31, 65};
    const uint8_t *input = bytes + 4;
    for (unsigned seed = 0; seed < 4; seed++) {
        for (unsigned i = 0; i < sizeof(bytes); i++)
            bytes[i] = seed == 0 ? 0 : seed == 1 ? 255 : (17+seed)*i + i*i;
        for (unsigned n = 0; n < sizeof(lengths)/sizeof(*lengths); n++) {
            for (unsigned prob = 0; prob < 256; prob++) {
                VPXRangeCoder c = {.code_word = 0xaced1234};
                int rc = ff_vpx_init_range_decoder(&c, input, lengths[n]);
                observe(&c, input, rc);
                if (rc < 0) continue;
                for (unsigned i = 0; i < 48; i++) {
                    int bit;
                    if (i % 4 == 0) bit = vpx_rac_get_prob(&c, prob);
                    else if (i % 4 == 1) bit = vpx_rac_get_prob_branchy(&c, (prob+i)&255);
                    else if (i % 4 == 2) bit = vpx_rac_get(&c);
                    else {
                        c.code_word = vpx_rac_renorm(&c);
                        bit = -2;
                    }
                    observe(&c, input, bit);
                    observe(&c, input, vpx_rac_is_end(&c));
                }
            }
        }
    }
    return ferror(stdout);
}
