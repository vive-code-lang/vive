/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/startcode.h"
#include "libavcodec/h264dsp.h"
#include "libavcodec/vc1dsp.h"
#include "libavutil/intreadwrite.h"

static void record(unsigned offset, uint32_t state)
{
    uint8_t out[6];
    AV_WB16(out, offset);
    AV_WB32(out + 2, state);
    fwrite(out, 1, sizeof(out), stdout);
}

static void chunks(uint8_t *data, int size, uint32_t initial, int step)
{
    const uint8_t *p = data;
    uint32_t state = initial;
    if (!size)
        record(avpriv_find_start_code(p, p, &state) - data, state);
    while (p < data + size) {
        const uint8_t *end = data + size;
        if (end - p > step)
            end = p + step;
        p = avpriv_find_start_code(p, end, &state);
        record(p - data, state);
    }
}

int main(void)
{
    H264DSPContext h264 = {0};
    VC1DSPContext vc1 = {0};
    ff_h264dsp_init(&h264, 8, 1);
    ff_vc1dsp_init(&vc1);
    uint8_t data[144];
    uint32_t random = 0xf1ecab;
    for (int length = 0; length <= 9; length++) {
        unsigned variants = 1;
        for (int i = 0; i < length; i++)
            variants *= 3;
        for (unsigned variant = 0; variant < variants; variant++) {
            unsigned value = variant;
            for (int i = 0; i < length; i++, value /= 3)
                data[i] = (const uint8_t[]){0, 1, 0xb6}[value % 3];
            static const uint32_t states[] = { 0xffffffff, 0, 1, 0x90000000, 0xffff0001 };
            for (unsigned i = 0; i < sizeof(states) / sizeof(*states); i++)
                chunks(data, length, states[i], 1 + variant % 6);
        }
    }
    for (int length = 0; length <= 65; length++) {
        for (int offset = 0; offset <= length + 8; offset++) {
            uint8_t *p = data + length % 8;
            memset(data, 0x5c, sizeof(data));
            p[offset] = 0;
            record(ff_startcode_find_candidate_c(p, length), 0);
            if (length) {
                record(h264.startcode_find_candidate(p, length), 0);
                record(vc1.startcode_find_candidate(p, length), 0);
            }
        }
        record(ff_startcode_find_candidate_c(data, -length), 0);
        for (int rep = 0; rep < 64; rep++) {
            for (int i = 0; i < length; i++) {
                random = random * 1664525U + 1013904223U;
                data[i] = (random & 7) < 2 ? 0 : (random & 7) == 2 ? 1 : random >> 24;
            }
            chunks(data, length, random, 1 + rep);
        }
    }
    return ferror(stdout) != 0;
}
