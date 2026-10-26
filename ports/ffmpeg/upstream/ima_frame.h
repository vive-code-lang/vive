/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_IMA_WAV_FRAME_H
#define VIVE_FFMPEG_IMA_WAV_FRAME_H

#include "ima_vive.h"
#include "libavutil/error.h"

static int vive_ima_frame(const uint8_t *src, uint8_t *const *planes, int samples, int channels)
{
    /* FFmpeg counted the complete 8-sample groups and allocated S16P planes. */
    int consumed = 4 * channels * (1 + (samples - 1) / 8);
    size_t plane_bytes = (size_t)samples * sizeof(int16_t);
    for (int ch = 0; ch < channels; ++ch) {
        uint64_t written;
        if (!vive_decode_ima_wav_plane(src, consumed, planes[ch], plane_bytes, channels, ch, &written))
            return AVERROR_INVALIDDATA;
        if (written != plane_bytes)
            return AVERROR_EXTERNAL;
#if HAVE_BIGENDIAN
        for (int i = 0; i < samples; ++i) {
            uint8_t *p = planes[ch] + (size_t)i * 2;
            uint8_t low = p[0];
            p[0] = p[1];
            p[1] = low;
        }
#endif
    }
    return consumed;
}

#endif
