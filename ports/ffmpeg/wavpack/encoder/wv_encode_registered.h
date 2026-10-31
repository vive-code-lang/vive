/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_encode_exports.h"

static int wv_write_residuals(WavPackEncodeContext *s, PutByteContext *pb)
{
    WavPackWords *w = &s->w;
    const int stereo = !(s->flags & WV_MONO_DATA);
    uint8_t fields[48];
    uint64_t written;
    int available = bytestream2_get_bytes_left_p(pb);
    if (available < 3)
        return AVERROR_BUFFER_TOO_SMALL;

    AV_WL64(fields, (uint32_t)w->pend_data);
    AV_WL32(fields+8, w->holding_one);
    AV_WL32(fields+12, w->zeros_acc);
    AV_WL32(fields+16, w->holding_zero);
    AV_WL32(fields+20, w->pend_count);
    for (int ch = 0; ch < 2; ++ch)
        for (int i = 0; i < 3; ++i)
            AV_WL32(fields+24+12*ch+4*i, w->c[ch].median[i]);

    if (!vive_wv_encode_words(fields, sizeof(fields), pb->buffer+3, available-3,
                              (const uint8_t *)s->samples[0], s->samples_size[0],
                              (const uint8_t *)s->samples[1], s->samples_size[1],
                              s->block_samples, stereo, HAVE_BIGENDIAN, &written))
        return AVERROR_BUFFER_TOO_SMALL;

    w->pend_data = AV_RL32(fields);
    w->holding_one = AV_RL32(fields+8);
    w->zeros_acc = AV_RL32(fields+12);
    w->holding_zero = AV_RL32(fields+16);
    w->pend_count = AV_RL32(fields+20);
    for (int ch = 0; ch < 2; ++ch)
        for (int i = 0; i < 3; ++i)
            w->c[ch].median[i] = AV_RL32(fields+24+12*ch+4*i);
    return (int)written;
}
