/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "config.h"
#include "libavutil/internal.h"
#include "libavcodec/snowdec.c"
#include "snow_decoder.h"
#include "entropy_adapter.h"
static uint32_t rng = 0xd041db11;
static unsigned random_word(void) { rng ^= rng << 13; rng ^= rng >> 17; return rng ^= rng << 5; }

int main(void)
{
    unsigned overreads = 0, count = 0;
    for (unsigned seed = 0; seed < 768; seed++) {
        uint8_t data[66 + AV_INPUT_BUFFER_PADDING_SIZE] = {0}, states[2][32];
        for (int i = 0; i < 66; i++) data[i] = seed % 11 == 0 ? 255 : seed % 17 ? random_word() : 0;
        for (int i = 0; i < 32; i++) states[0][i] = states[1][i] = 1 + random_word() % 255;
        RangeCoder a, b;
        int length = random_word() % 67;
        ff_init_range_decoder(&a, data, length);
        ff_build_rac_states(&a, 0.05 * (1LL << 32), 248);
        uint8_t transitions[512];
        uint64_t low, range, cursor, end;
        if (!vive_snow_start_coder(data, sizeof(data), transitions, sizeof(transitions), length,
                                   &low, &range, &cursor, &end) || low != a.low || range != a.range ||
            cursor != a.bytestream - data || end != a.bytestream_end - data ||
            memcmp(a.zero_state, transitions, 256) || memcmp(a.one_state, transitions + 256, 256)) return 1;
        b = a;
        for (int i = 0; i < 160; i++) {
            int op = random_word() % 3, arg = op == 2 ? (int)(random_word() % 17) - 4 : random_word() & 1;
            int expected = op == 2 ? get_symbol2(&a,states[0],arg) :
                           op == 1 ? get_symbol(&a,states[0],arg) : get_rac(&a,states[0]);
            int actual = snow_read(&b,states[1],op,arg);
            if (expected != actual || a.low != b.low || a.range != b.range || a.overread != b.overread ||
                a.bytestream != b.bytestream || memcmp(states[0],states[1],32)) {
                fprintf(stderr,"Snow entropy packet %u op %d step %d: result %d/%d, overread %d/%d\n",
                        seed,op,i,expected,actual,a.overread,b.overread);
                return 1;
            }
            overreads += a.overread != 0; count++;
        }
    }
    printf("%u Snow arithmetic coder events matched including %u after physical end of input\n",count,overreads);
    return 0;
}
