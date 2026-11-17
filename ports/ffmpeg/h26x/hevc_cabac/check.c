/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/cabac_functions.h"
#include "libavcodec/defs.h"
#include "libavcodec/h264dec.h"
#include "hevc_cabac.h"
#include "avc_cabac_input.h"

static uint32_t state = 0x124c9813;
static unsigned random_word(void)
{
    state = 1664525 * state + 1013904223;
    return state >> 8;
}

static void mismatch(int seed, int step, const char *what)
{
    fprintf(stderr, "%s mismatch at CABAC case %d step %d\n", what, seed, step);
    exit(1);
}

static void picture_end_refills(void)
{
    static H264Context h;
    static H264SliceContext sl;
    sl.h264 = &h;
    uint8_t rbsp[160];
    for (unsigned i = 0; i < sizeof(rbsp); i++) rbsp[i] = i;
    h.pkt.rbsp.rbsp_buffer = rbsp;
    h.pkt.rbsp.rbsp_buffer_alloc_size = sizeof(rbsp);
    /* The picture splitter reserves a larger backing buffer than the trailing
     * padding guaranteed to a standalone CABAC reader. */
    for (int over = -2; over <= 85; over++) {
        for (int refill = 0; refill <= 1; refill++) {
            unsigned initial = refill ? 65536 : 31506944;
            CABACContext c = { .low = initial, .range = 270, .bytestream_start = rbsp,
                               .bytestream_end = rbsp + 8, .bytestream = rbsp + 8 + over };
            FFCabacView standalone = ff_vive_cabac_input(&c);
            sl.cabac = c;
            FFCabacView picture = ff_vive_avc_slice_input(&sl.cabac);
            if (standalone.size != FFMAX(0, AV_INPUT_BUFFER_PADDING_SIZE - over))
                mismatch(over, refill, "standalone readable extent");
            uint64_t offset = c.bytestream - rbsp;
            uint64_t low, range, consumed, result;
            int expected = get_cabac_terminate(&c);
            if (!vive_h26x_terminate(picture.data, picture.size, initial, 270,
                                     offset, picture.end, ff_vive_cabac_read_mode(),
                                     &low, &range, &consumed, &result) ||
                result != expected || low != (unsigned)c.low || range != c.range ||
                offset + consumed != (size_t)(c.bytestream - rbsp))
                mismatch(over, refill, "slice termination in the backing picture");
        }
    }
}

int main(void)
{
    picture_end_refills();
    const unsigned mode = ff_vive_cabac_read_mode();
    unsigned transitions = 0, invalid = 0, exhausted = 0;
    for (int run = 0; run < 2048; run++) {
        uint8_t data[130 + 2 * 256 * 16 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 };
        int size = run & 127;
        uint8_t *src = data + (run & 1);
        for (int i = 0; i < size; i++) src[i] = random_word();
        if ((run & 31) == 0 && size > 2) src[0] = src[1] = 255;
        CABACContext ref;
        uint64_t low, used, valid, range = 510;
        int code = ff_init_cabac_decoder(&ref, src, size);
        if (!vive_h26x_start(src, 2 + ((uintptr_t)src & 1), (uintptr_t)src & 1,
                             &low, &used, &valid) || (code >= 0) != valid ||
            low != (uint32_t)ref.low || used != (size_t)(ref.bytestream-src))
            mismatch(run, -1, "initial state");
        if (!valid) { invalid++; continue; }
        uint8_t context = run & 127;
        for (int i = 0; i < 256; i++) {
            ptrdiff_t rem = size - (ptrdiff_t)used;
            const size_t readable = sizeof(data) - (src - data) - used;
            const uint64_t end = rem > 0 ? rem : 0;
            uint64_t nl, nr = range, consumed, result, expected = 0;
            unsigned choice = random_word() % 14;
            if (choice < 7) {
                uint64_t updated;
                if (!vive_h26x_decision(src+used, readable, low, range, context, end, mode,
                                        &nl, &nr, &consumed, &updated, &result))
                    mismatch(run, i, "decision refused");
                expected = get_cabac(&ref, &context);
                if (context != updated) mismatch(run, i, "probability transition");
            } else if (choice < 10) {
                int bits = random_word() % 17;
                if (!vive_h26x_bypass_field(src+used, readable, low, range, bits, end, mode,
                                            &nl, &consumed, &result))
                    mismatch(run, i, "field refused");
                for (int k = 0; k < bits; k++)
                    expected = (expected << 1) | get_cabac_bypass(&ref);
            } else if (choice < 12) {
                int limit = random_word() % 13;
                if (!vive_h26x_bypass_unary(src+used, readable, low, range, limit, end, mode,
                                            &nl, &consumed, &result))
                    mismatch(run, i, "unary refused");
                while (expected < limit && get_cabac_bypass(&ref)) expected++;
            } else if (choice == 12) {
                int signed_one = (int)(random_word() & 65535) - 32768;
                if (!vive_h26x_bypass_sign(src + used, readable, low, range, signed_one, end, mode,
                                           &nl, &consumed, &result))
                    mismatch(run, i, "signed bypass refused");
                expected = (uint64_t)(int64_t)get_cabac_bypass_sign(&ref, signed_one);
            } else {
                if (!vive_h26x_terminate(src+used, readable, low, range, used, end, mode,
                                         &nl, &nr, &consumed, &result))
                    mismatch(run, i, "termination refused");
                expected = get_cabac_terminate(&ref);
            }
            used += consumed;
            low = nl;
            range = nr;
            transitions++;
            if (result != expected || low != (uint32_t)ref.low || range != ref.range ||
                used != (size_t)(ref.bytestream-src))
                mismatch(run, i, "decoded bit, low, range or cursor");
            if (used >= (unsigned)size) exhausted++;
            if (choice == 13 && result) break;
        }
    }
    printf("%u CABAC transitions matched stock, %u at/past the nominal end and %u invalid starts\n",
           transitions, exhausted, invalid);
    return 0;
}
