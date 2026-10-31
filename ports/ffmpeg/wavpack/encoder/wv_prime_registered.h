/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_encode_exports.h"

static int wv_prime_channel(WavPackEncodeContext *s, int channel, int count)
{
    WvChannel *c = &s->w.c[channel];
    uint8_t state[12];
    for (int i=0; i<3; ++i)
        AV_WL32(state+4*i, c->median[i]);
    if (!vive_wv_prime_words((uint8_t *)s->best_buffer[channel], s->best_buffer_size[channel],
                             state, sizeof(state), count, 1, HAVE_BIGENDIAN))
        return AVERROR_INVALIDDATA;
    for (int i=0; i<3; ++i)
        c->median[i] = AV_RL32(state+4*i);
    return 0;
}
