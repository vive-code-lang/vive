/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "image.h"

#ifdef VIVE_SWS_WITH_FFMPEG
#include "config.h"
#if ARCH_X86
#include "libavutil/x86/cpu.h"
#endif
#endif

static unsigned horizontal_lanes(void)
{
#ifdef VIVE_SWS_WITH_FFMPEG
#if ARCH_X86
    int flags = av_get_cpu_flags();
    if (EXTERNAL_SSE2(flags) || EXTERNAL_SSSE3(flags) || EXTERNAL_SSE4(flags))
        return 4;
#endif
#elif defined(__x86_64__) || defined(__i386__)
    if (__builtin_cpu_supports("sse2"))
        return 4;
#endif
    return 1;
}

bool vive_sws_image(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size,
                    uint64_t from, uint64_t to, uint64_t width, uint64_t height,
                    uint64_t src_stride, uint64_t dst_stride, uint64_t *written)
{
    unsigned lanes = to <= VIVE_SWS_MONOB && (width & 7) ? horizontal_lanes() : 1;
    return vive_sws_image_lanes(src, src_size, dst, dst_size, from, to, width, height,
                                src_stride, dst_stride, lanes, written);
}
