/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef SWR_CONVERT_VIVE_H
#define SWR_CONVERT_VIVE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "../../avutil/overlap_view.h"

#if ARCH_AARCH64
#include "libavutil/aarch64/cpu.h"
#elif ARCH_ARM
#include "libavutil/arm/cpu.h"
#elif ARCH_X86 && HAVE_X86ASM
#include "libavutil/x86/cpu.h"
#endif

bool vive_swr_convert_setup(uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_swr_convert_plane(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

static unsigned ff_vive_audio_cpu(void)
{
#if ARCH_AARCH64 || ARCH_ARM
    return !!have_neon(av_get_cpu_flags());
#elif ARCH_X86 && HAVE_X86ASM
    int flags = av_get_cpu_flags();
    return 2U * !!EXTERNAL_SSE2(flags) + 4U * !!EXTERNAL_AVX(flags) + 8U * !!EXTERNAL_AVX2_FAST(flags)
         + 16U * !!EXTERNAL_SSE(flags) + 32U * !!EXTERNAL_SSSE3(flags) + 64U * !!EXTERNAL_AVX_FAST(flags);
#else
    return 0;
#endif
}

typedef struct SwrViveAudio {
    const AudioConvert *ctx;
    const AudioData *input;
    AudioData *output;
    size_t is, os;
    unsigned rule;
    uint8_t staged[8][16 * sizeof(int32_t)];
} SwrViveAudio;

bool vive_swr_convert_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_swr_audio_registers(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_swr_audio_capture(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_swr_audio_publish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_swr_audio_address(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_swr_audio_route(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_swr_audio_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool ff_swr_audio_address(uint64_t handle, uint64_t output, uint64_t plane, uint64_t *address)
{
    const SwrViveAudio *a = (const void *)(uintptr_t)handle;
    *address = (uintptr_t)(output ? a->output : a->input)->ch[plane];
    return true;
}

bool ff_swr_audio_route(uint64_t handle, uint64_t channel, uint64_t *source, uint64_t *present)
{
    const SwrViveAudio *a = (const void *)(uintptr_t)handle;
    *source = a->ctx->ch_map ? (int64_t)a->ctx->ch_map[channel] : (int64_t)channel;
    *present = a->output->ch[channel] != NULL;
    return true;
}

bool ff_swr_audio_plane(uint64_t handle, uint64_t ich, uint64_t och, uint64_t at,
                        uint64_t count, uint64_t is, uint64_t os, uint64_t rule)
{
    const SwrViveAudio *a = (const void *)(uintptr_t)handle;
    const uint8_t *src = (int64_t)ich < 0 ? a->ctx->silence : a->input->ch[ich];
    uint8_t *dst = a->output->ch[och] + at * os;
    src += at * is;
    size_t sn = (count - 1) * is + a->input->bps, dn = (count - 1) * os + a->output->bps;
    FFViveOverlapView v = ff_vive_overlap_view(src, sn, dst, dn);
    return vive_swr_convert_plane(v.prefix, v.before, v.suffix, v.after, dst, dn,
                                  a->ctx->in_kind, a->ctx->out_kind, count, is, os,
                                  rule, count, HAVE_BIGENDIAN, v.middle, v.shared);
}

/* Explicit temporary storage for the vector loads which precede overlapping
 * stores. Each read and write still crosses a checked byte-view boundary. */
bool ff_swr_audio_registers(uint64_t handle, uint64_t is, uint64_t os, uint64_t rule)
{
    SwrViveAudio *a = (void *)(uintptr_t)handle;
    a->is = is;
    a->os = os;
    a->rule = rule;
    return true;
}

bool ff_swr_audio_capture(uint64_t handle, uint64_t channel, uint64_t row, uint64_t frame, uint64_t n)
{
    SwrViveAudio *a = (void *)(uintptr_t)handle;
    size_t iw = a->input->bps, ow = a->output->bps;
    const uint8_t *src = a->input->ch[channel] + frame * a->is;
    uint8_t *dst = a->staged[row] + (frame & 15) * ow;
    return vive_swr_convert_plane(src, (n - 1) * a->is + iw, NULL, 0, dst, n * ow,
                                  a->ctx->in_kind, a->ctx->out_kind, n, a->is, ow,
                                  a->rule, n, HAVE_BIGENDIAN, 0, 0);
}

bool ff_swr_audio_publish(uint64_t handle, uint64_t channel, uint64_t row, uint64_t frame, uint64_t n)
{
    SwrViveAudio *a = (void *)(uintptr_t)handle;
    size_t ow = a->output->bps;
    const uint8_t *src = a->staged[row] + (frame & 15) * ow;
    uint8_t *dst = a->output->ch[channel] + frame * a->os;
    return vive_swr_convert_plane(src, n * ow, NULL, 0, dst, (n - 1) * a->os + ow,
                                  a->ctx->out_kind, a->ctx->out_kind, n, ow, a->os,
                                  0, n, HAVE_BIGENDIAN, 0, 0);
}

static int ff_vive_audio_convert(const AudioConvert *ctx, AudioData *out, const AudioData *in, int len)
{
    SwrViveAudio job;
    job.ctx = ctx;
    job.input = in;
    job.output = out;
    return vive_swr_convert_frame((uintptr_t)&job, ctx->channels, len, in->ch_count,
                                 in->planar, out->planar, in->bps, out->bps, ctx->rounding,
                                 ctx->block, ctx->ch_map != NULL) ? 0 : AVERROR(EINVAL);
}

#endif
