/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_PCM24_FRAME_H
#define VIVE_FFMPEG_PCM24_FRAME_H

#include "pcm24_vive.h"
#include "libavutil/error.h"

static int vive_pcm24_convert(vive_pcm24_bulk *fn, const uint8_t *src, size_t input,
                              uint8_t *dst, size_t capacity)
{
    uint64_t written;
    if (!fn(src, input, dst, capacity, &written) || written != capacity)
        return AVERROR_EXTERNAL;
    return 0;
}

#if HAVE_BIGENDIAN
/* AV_SAMPLE_FMT_S32 is native-endian. The Vive boundary uses S32LE. Read
 * the entire source word first so decoding can reverse in the output frame. */
static void vive_pcm24_swap32(uint8_t *dst, const uint8_t *src, size_t count)
{
    for (size_t i = 0; i < count; ++i, src += 4, dst += 4) {
        uint8_t a = src[0], b = src[1], c = src[2], d = src[3];
        dst[0] = d;
        dst[1] = c;
        dst[2] = b;
        dst[3] = a;
    }
}
#endif

static int vive_pcm24_encode(const uint8_t *src, uint8_t *dst, size_t count)
{
#if HAVE_BIGENDIAN
    uint8_t little[512];
    while (count) {
        size_t n = count < sizeof(little) / 4 ? count : sizeof(little) / 4;
        int err;
        vive_pcm24_swap32(little, src, n);
        err = vive_pcm24_convert(vive_encode_s24be, little, 4*n, dst, 3*n);
        if (err < 0)
            return err;
        src += 4*n;
        dst += 3*n;
        count -= n;
    }
    return 0;
#else
    return vive_pcm24_convert(vive_encode_s24be, src, 4*count, dst, 3*count);
#endif
}

static int vive_pcm24_decode(const uint8_t *src, uint8_t *dst, size_t count)
{
    int err = vive_pcm24_convert(vive_decode_s24be, src, 3*count, dst, 4*count);
#if HAVE_BIGENDIAN
    if (err >= 0)
        vive_pcm24_swap32(dst, dst, count);
#endif
    return err;
}

#endif
