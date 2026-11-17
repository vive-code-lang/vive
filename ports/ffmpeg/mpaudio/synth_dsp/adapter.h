/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included from MPEG DSP's fixed and floating template instantiations. */
#include <stdbool.h>
#include "libavutil/avassert.h"
#include "vive_mpa_synth_dispatch.h"
#if USE_FLOATS
#include "vive_mp3_dct32.h"
#include "vive_mpa_synth_dct.h"
bool vive_mp3_float_window(const uint8_t *, size_t, const uint8_t *, size_t,
                           const uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t *);
bool vive_mp3_float_window_host(const uint8_t *, size_t, const uint8_t *, size_t,
                                const uint8_t *, size_t, uint8_t *, size_t,
                                uint64_t, uint64_t, uint64_t *);
#else
bool vive_mpa_window_fixed(const uint8_t *, size_t, const uint8_t *, size_t,
                           uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif

/* In-place output feeds earlier stores into later taps. The selected callback
 * observes those writes directly, including gaps or reverse output strides. */
static inline bool vive_mpa_scatter_overlaps(const OUT_INT *pcm, ptrdiff_t stride,
                                            const void *input, size_t bytes)
{
    const uintptr_t base = (uintptr_t)input;
    const uintptr_t first = (uintptr_t)pcm;
    const uintptr_t last = (uintptr_t)(pcm + 31 * stride);
    if (FFMAX(first, last) + sizeof(*pcm) <= base || FFMIN(first, last) >= base + bytes)
        return false;
    for (int i = 0; i < 32; i++) {
        const uintptr_t at = (uintptr_t)(pcm + i * stride);
        if (at < base + bytes && base < at + sizeof(*pcm))
            return true;
    }
    return false;
}

static inline bool vive_mpa_apply(MPA_INT *ring, MPA_INT *window, int *dither,
                                  OUT_INT *pcm, ptrdiff_t stride, int order, bool scalar)
{
    OUT_INT block[32];
    uint64_t result;
#if USE_FLOATS
    if (order < 0)
        return false;
    /* SIMD callbacks never read the dither argument. */
    const uint32_t seed = scalar ? (uint32_t)*dither : 0;
#endif
    const size_t window_bytes = (scalar ? 512 : (USE_FLOATS ? 768 : 513)) * sizeof(*window);
    if (vive_mpa_scatter_overlaps(pcm, stride, ring, 512 * sizeof(*ring)) ||
        vive_mpa_scatter_overlaps(pcm, stride, window, window_bytes))
        return false;
#if USE_FLOATS
    memcpy(ring + 512, ring, 32 * sizeof(*ring));
    const uint8_t *history = (const uint8_t *)ring;
    if (!vive_mp3_float_window(history, 2048, history, 128, (const uint8_t *)window,
                               window_bytes, (uint8_t *)block, sizeof(block), order,
                               seed, &result) &&
        !vive_mp3_float_window_host(history, 2048, history, 128, (const uint8_t *)window,
                                    window_bytes, (uint8_t *)block, sizeof(block), order,
                                    seed, &result))
        return false;
    if (scalar)
        *dither = 0;
#else
    uint64_t clipped;
    memcpy(ring + 512, ring, 32 * sizeof(*ring));
    if (!vive_mpa_window_fixed((const uint8_t *)ring, 2048, (const uint8_t *)window,
                               window_bytes, (uint8_t *)block, sizeof(block), (uint32_t)*dither,
                               HAVE_BIGENDIAN, !scalar, &result, &clipped))
        return false;
    *dither = (int)result;
#if ARCH_AARCH64 && HAVE_NEON
    if (!scalar && clipped) {
        uint64_t status;
        __asm__ volatile ("mrs %0, fpsr" : "=r"(status));
        __asm__ volatile ("msr fpsr, %0" : : "r"(status | (UINT64_C(1) << 27)));
    }
#endif
#endif
    if (stride == 0) {
        /* The middle sample is the final write in the source callback. */
        *pcm = block[16];
    } else {
        for (int i = 0; i < 32; i++)
            pcm[i * stride] = block[i];
    }
    return true;
}

typedef struct ViveMpaSlot {
    MPADSPContext *dsp;
    MPA_INT *ring, *window, *bands;
    int *dither;
    OUT_INT *pcm;
    ptrdiff_t stride;
} ViveMpaSlot;

bool RENAME(vive_mpa_synth_filter)(uint64_t slot, uint64_t offset, uint64_t *next);
bool RENAME(ff_vive_mpa_dct)(uint64_t slot, uint64_t offset);
bool RENAME(ff_vive_mpa_window)(uint64_t slot, uint64_t offset);

bool RENAME(ff_vive_mpa_dct)(uint64_t slot, uint64_t offset)
{
    ViveMpaSlot *s = (ViveMpaSlot *)(uintptr_t)slot;
    MPA_INT *dest = s->ring + (int)offset;
#if USE_FLOATS
    if (s->dsp->dct32_float != ff_dct32_float &&
        vive_mpa_float_dct(dest, s->bands, mp3_dct32_profile(s->dsp)))
        return true;
#endif
    s->dsp->RENAME(dct32)(dest, s->bands);
    return true;
}

bool RENAME(ff_vive_mpa_window)(uint64_t slot, uint64_t offset)
{
    ViveMpaSlot *s = (ViveMpaSlot *)(uintptr_t)slot;
    MPA_INT *ring = s->ring + (int)offset;
#if USE_FLOATS
    if (s->dsp->apply_window_float != ff_mpadsp_apply_window_float) {
        int order = vive_mpa_float_window_order(s->dsp, s->stride);
        if (vive_mpa_apply(ring, s->window, s->dither, s->pcm, s->stride, order, false))
            return true;
    }
#elif ARCH_AARCH64 && HAVE_NEON
    if (s->dsp->apply_window_fixed == ff_mpadsp_apply_window_fixed_neon &&
        vive_mpa_apply(ring, s->window, s->dither, s->pcm, s->stride, 0, false))
        return true;
#endif
    s->dsp->RENAME(apply_window)(ring, s->window, s->dither, s->pcm, s->stride);
    return true;
}
