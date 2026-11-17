/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "crc_vive.h"

enum { CRC_SOFTWARE = 1, CRC_X86_FOLD, CRC_ARM_IEEE };

static int crc_machine(void)
{
#if ARCH_X86 && HAVE_CLMUL_EXTERNAL
    if (EXTERNAL_CLMUL(av_get_cpu_flags())) return CRC_X86_FOLD;
#elif ARCH_AARCH64 && HAVE_ARM_CRC
    if (have_arm_crc(av_get_cpu_flags())) return CRC_ARM_IEEE;
#endif
    return CRC_SOFTWARE;
}

int av_crc_init(AVCRC *ctx, int le, int bits, uint32_t poly, int size)
{
    return vive_crc_init((uint8_t *)ctx, size > 0 ? size : 0, le != 0, (unsigned)bits,
                         poly, crc_machine(), CONFIG_SMALL, HAVE_BIGENDIAN) ? 0 : AVERROR(EINVAL);
}

uint32_t av_crc(const AVCRC *ctx, uint32_t seed, const uint8_t *data, size_t len)
{
    /* A built-in Arm tag has one word. Folding descriptors have 17. The
       software table's own sentinel distinguishes its two permitted extents. */
    size_t words = ctx[0] == 5 ? 1 : ctx[0] ? 17 : !CONFIG_SMALL && !ctx[256] ? 1024 : 257;
    uint64_t out;
    av_assert0(vive_crc_update((const uint8_t *)ctx, words * sizeof(*ctx), data, len,
                               seed, (uintptr_t)data & 3, HAVE_BIGENDIAN, &out));
    return out;
}
