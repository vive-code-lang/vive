/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_HEADPHONE_TIME_H
#define VIVE_FFMPEG_HEADPHONE_TIME_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_headphone_time(const uint8_t *src, size_t src_bytes, const uint8_t *ir, size_t ir_bytes,
                         uint8_t *dst, size_t dst_bytes, uint8_t *ring, size_t ring_bytes,
                         uint8_t *temp, size_t temp_bytes, uint8_t *lanes, size_t lane_bytes,
                         uint64_t channels, uint64_t ear,
                         uint64_t length, uint64_t padded, uint64_t capacity, uint64_t cursor,
                         uint64_t lfe, uint64_t gain, uint64_t big, uint64_t mode,
                         uint64_t *next, uint64_t *clipped);
#endif

#if defined(VIVE_HEADPHONE_IMPLEMENTATION) || defined(VIVE_HEADPHONE_TIME_DISPATCH)
#ifndef VIVE_HEADPHONE_TIME_DISPATCH_H
#define VIVE_HEADPHONE_TIME_DISPATCH_H
#include "config.h"
#include "libavutil/cpu.h"
#if ARCH_AARCH64
#include "libavutil/aarch64/cpu.h"
#elif ARCH_ARM
#include "libavutil/arm/cpu.h"
#elif ARCH_X86
#include "libavutil/x86/cpu.h"
#elif ARCH_RISCV
#include "libavutil/riscv/cpu.h"
#endif

static inline int vhp_time_mode(void)
{
#if ARCH_AARCH64
    if (have_neon(av_get_cpu_flags())) return 1;
#elif ARCH_ARM
    if (have_neon(av_get_cpu_flags())) return 2;
    return 8;
#elif ARCH_X86
#if HAVE_X86ASM
    int flags = av_get_cpu_flags();
    if (EXTERNAL_FMA3_FAST(flags)) return 4;
    if (EXTERNAL_SSE(flags)) return 3;
#endif
#if defined(__clang__) && defined(__OPTIMIZE__)
    return 6;
#else
    return 7;
#endif
#elif ARCH_RISCV && HAVE_RVV
    int flags = av_get_cpu_flags();
    if ((flags & AV_CPU_FLAG_RVB) && (flags & AV_CPU_FLAG_RVV_F32)) return 5;
#endif
    return 0;
}

static inline size_t vhp_time_extra(int mode, size_t aligned_taps)
{
#if ARCH_RISCV && HAVE_RVV
    if (mode == 5) {
        size_t lanes = ff_get_rv_vlenb() * 2;
        return lanes < aligned_taps ? lanes : aligned_taps;
    }
#endif
    return mode == 4 ? 32 : 0;
}
#endif
#endif

#ifdef VIVE_HEADPHONE_IMPLEMENTATION
#include "libavutil/intfloat.h"

static int headphone_convolute(AVFilterContext *ctx, void *arg, int jobnr, int nb_jobs)
{
    HeadphoneContext *s = ctx->priv;
    ThreadData *td = arg;
    size_t channels = td->in->ch_layout.nb_channels;
    size_t samples = td->in->nb_samples;
    size_t padded = (size_t)s->air_len * sizeof(float);
    size_t capacity = (size_t)s->buffer_length * sizeof(float);
    uint64_t next, clipped;
    if (!vive_headphone_time(td->in->data[0], samples * channels * sizeof(float),
                             (const uint8_t *)td->ir[jobnr], channels * padded,
                             td->out->data[0], samples * 2 * sizeof(float),
                             (uint8_t *)td->ringbuffer[jobnr], channels * capacity,
                             (uint8_t *)td->temp_src[jobnr], padded,
                             (uint8_t *)(td->temp_src[jobnr] + s->air_len),
                             vhp_time_extra(s->time_mode, s->air_len) * sizeof(float), channels, jobnr,
                             s->ir_len, s->air_len, s->buffer_length, td->write[jobnr],
                             s->lfe_channel, av_float2int(s->gain_lfe), HAVE_BIGENDIAN,
                             s->time_mode, &next, &clipped))
        return AVERROR_BUG;
    td->write[jobnr] = next;
    td->n_clippings[jobnr] += clipped;
    return 0;
}
#endif
