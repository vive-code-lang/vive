/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_PCM_H
#define VIVE_FFMPEG_PCM_H

#include "vive_g711.h"
#include "libavutil/error.h"

static int vive_pcm_convert(vive_g711_bulk *convert, const uint8_t *src,
                            size_t src_bytes, uint8_t *dst, size_t dst_bytes)
{
    uint64_t written;
    if (!convert(src, src_bytes, dst, dst_bytes, &written) || written != dst_bytes)
        return AVERROR_EXTERNAL;
    return 0;
}

#if HAVE_BIGENDIAN
/* AV_SAMPLE_FMT_S16 is native-endian. Vive accepts packed S16LE bytes. */
static void vive_pcm_swap16(uint8_t *dst, const uint8_t *src, size_t samples)
{
    for (size_t i = 0; i < samples; ++i) {
        uint8_t first = src[2 * i];
        dst[2 * i] = src[2 * i + 1];
        dst[2 * i + 1] = first;
    }
}
#endif

static int vive_pcm_encode(vive_g711_bulk *convert, const uint8_t *src,
                           uint8_t *dst, size_t samples)
{
#if HAVE_BIGENDIAN
    uint8_t little[512];
    while (samples) {
        size_t n = samples < sizeof(little) / 2 ? samples : sizeof(little) / 2;
        int ret;
        vive_pcm_swap16(little, src, n);
        ret = vive_pcm_convert(convert, little, n * 2, dst, n);
        if (ret < 0)
            return ret;
        samples -= n;
        src += n * 2;
        dst += n;
    }
    return 0;
#else
    return vive_pcm_convert(convert, src, samples * 2, dst, samples);
#endif
}

static int vive_pcm_decode(vive_g711_bulk *convert, const uint8_t *src,
                           uint8_t *dst, size_t samples)
{
    int ret = vive_pcm_convert(convert, src, samples, dst, samples * 2);
#if HAVE_BIGENDIAN
    if (ret == 0)
        vive_pcm_swap16(dst, dst, samples);
#endif
    return ret;
}

#endif
