/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/log.h"
#include "libavcodec/jpeg2000htdec.h"

int candidate_ht(const Jpeg2000DecoderContext *, Jpeg2000CodingStyle *, Jpeg2000T1Context *,
                 Jpeg2000Cblk *, int, int, int, uint8_t);

static uint32_t random_word(uint32_t *state)
{
    *state ^= *state << 13;
    *state ^= *state >> 17;
    *state ^= *state << 5;
    return *state;
}

int main(void)
{
    Jpeg2000DecoderContext decoder = {0};
    Jpeg2000CodingStyle style = {0};
    enum { cases = 5000 };
    int success[4] = {0}, refused = 0;
    uint32_t rng = 108693;
    av_log_set_level(AV_LOG_QUIET);
    for (int i = 0; i < cases; i++) {
        Jpeg2000T1Context baseline, candidate;
        Jpeg2000Cblk a = {0}, b;
        uint8_t packet[1024], copy[1024];
        int width = 1 + random_word(&rng) % 33, height = 1 + random_word(&rng) % 29;
        int cleanup = 2 + random_word(&rng) % 140;
        int refinement = random_word(&rng) % 39;
        int suffix = 2 + random_word(&rng) % (cleanup-1);
        int mb = 1 + random_word(&rng) % 26, roi = i % 8;
        if (i >= 4800) {
            static const int extreme[][2] = {{4,1024}, {1024,4}, {1,1024}, {1024,1}, {64,64}};
            width = extreme[i % 5][0];
            height = extreme[i % 5][1];
        }
        for (int j = 0; j < sizeof(packet); j++)
            packet[j] = random_word(&rng);
        if (i % 4 == 0)
            memset(packet, 0, cleanup);
        if (i % 7 == 1)
            memset(packet, 255, cleanup);
        if (i % 31 == 0)
            suffix = 0;
        packet[cleanup-2] = (packet[cleanup-2] & 0xf0) | (suffix & 15);
        packet[cleanup-1] = suffix >> 4;

        a.npasses = i % 25;
        a.zbp = i % 30;
        a.modes = i & 8;
        a.length = cleanup + refinement;
        a.pass_lengths[0] = cleanup;
        a.pass_lengths[1] = refinement;
        if (i % 43 == 0)
            a.pass_lengths[0] = 1;
        if (i % 37 == 0)
            a.length++;
        a.data = packet;
        a.data_allocated = sizeof(packet);
        b = a;
        memcpy(copy, packet, sizeof(copy));
        b.data = copy;
        memset(&baseline, 0x9a, sizeof(baseline));
        baseline.stride = width + 2;
        candidate = baseline;
        int good = ff_jpeg2000_decode_htj2k(&decoder, &style, &baseline, &a, width, height, mb, roi);
        int actual = candidate_ht(&decoder, &style, &candidate, &b, width, height, mb, roi);
        if (good != actual || a.zbp != b.zbp || memcmp(&baseline, &candidate, sizeof(baseline)) ||
            memcmp(packet, copy, sizeof(packet))) {
            fprintf(stderr, "case=%d width=%d height=%d passes=%d cleanup=%d ref=%d suffix=%d "
                            "stock=%d checked=%d zbp=%d/%d\n",
                    i, width, height, a.npasses, cleanup, refinement, suffix,
                    good, actual, a.zbp, b.zbp);
            for (int j = 0; j < baseline.stride*height; j++)
                if (baseline.data[j] != candidate.data[j]) {
                    fprintf(stderr, "coefficient[%d]=%08x/%08x\n", j, baseline.data[j], candidate.data[j]);
                    break;
                }
            return 1;
        }
        if (good >= 0)
            success[a.npasses ? 1 + (a.npasses-1)%3 : 0]++;
        else
            refused++;
    }
    printf("%d stock comparisons; zero pass %d; cleanup %d; two passes %d; three passes %d; refused %d\n",
           cases, success[0], success[1], success[2], success[3], refused);
    return 0;
}
