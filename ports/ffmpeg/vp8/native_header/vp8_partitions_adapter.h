/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp8_native_header_vive.h"
#include "native_cursor.h"

static av_always_inline int vive_vp8_setup_partitions(VP8Context *s, const uint8_t *buf, int size)
{
    VPXRangeCoder *c = &s->c;
    uint8_t plan[96];
    uint64_t range, progress;
    /* A one-byte final partition still seeds VPX from three AVPacket bytes. */
    if (!vive_vp8_native_partitions(c->buffer, vive_vp8_span(c), buf, (size_t)size + 2, plan, sizeof(plan),
               c->high, (int64_t)c->bits + 16, c->code_word, size, &range, &progress))
        return AVERROR_INVALIDDATA;
    vive_vp8_cursor(c, range, progress, 4);
    s->num_coeff_partitions = (progress >> 8) & 15;
    for (int i = 0; i < s->num_coeff_partitions; i++) {
        unsigned offset = AV_RL32(plan + i*8);
        unsigned length = AV_RL32(plan + i*8 + 4);
        s->coeff_partition_size[i] = length;
        s->coeff_partition[i] = (VPXRangeCoder){ .high = 255, .bits = -16, .buffer = buf + offset + 3,
                .end = buf + offset + length, .code_word = AV_RL32(plan + 64 + i*4) };
    }
    return 0;
}
