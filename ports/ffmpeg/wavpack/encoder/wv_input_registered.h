/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_encode_exports.h"

static int wv_input_plane(WavPackEncodeContext *s, const AVFrame *frame, unsigned channel, unsigned scratch)
{
    const uint8_t *data = frame->extended_data[channel];
    const AVBufferRef *owner = av_frame_get_plane_buffer(frame, channel);
    size_t extent = FFMAX(frame->linesize[0], 0);
    if (frame->buf[0] && !owner)
        return AVERROR_INVALIDDATA;
    if (owner) {
        uintptr_t offset = (uintptr_t)data - (uintptr_t)owner->data;
        if (offset > owner->size)
            return AVERROR_INVALIDDATA;
        extent = FFMIN(extent, owner->size - offset);
    }
    if (!vive_wv_fill_input(data, data ? extent : 0, (uint8_t *)s->samples[scratch],
                            s->samples_size[scratch], frame->nb_samples, s->avctx->sample_fmt,
                            s->avctx->bits_per_raw_sample, HAVE_BIGENDIAN))
        return AVERROR_INVALIDDATA;
    return 0;
}
