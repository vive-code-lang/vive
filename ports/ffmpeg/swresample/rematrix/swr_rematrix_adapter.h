/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg libswresample/rematrix.c, Copyright (C) 2011–2012 Michael Niedermayer. */
#ifndef SWR_REMATRIX_ADAPTER_H
#define SWR_REMATRIX_ADAPTER_H
#include "swr_rematrix_vive.h"
#include "libavutil/intfloat.h"
#if ARCH_X86 && HAVE_X86ASM
#include "libavutil/x86/cpu.h"
#endif

enum { SWR_MIX_S16, SWR_MIX_S32, SWR_MIX_FLT, SWR_MIX_DBL, SWR_MIX_PACKED_S16 };

/* SwrContext owns each matrix and AudioData owns the array of plane pointers.
 * Only these adapters borrow either host structure. The reduction tile never
 * aliases an input or output, even when the caller requests in-place mixing. */
typedef struct {
    SwrContext *s;
    AudioData *in, *out;
    unsigned length, mode, width, packed;
    uint64_t tile[2][64];
} FFViveMixJob;

static int vive_layout_policy(const AVChannelLayout *layout)
{
    int mapped = layout->order == AV_CHANNEL_ORDER_NATIVE;
    uint64_t sane;
    if (layout->order == AV_CHANNEL_ORDER_CUSTOM) {
        mapped = 1;
        for (int i = 0; i < layout->nb_channels; i++)
            if (layout->u.map[i].id >= 64)
                mapped = 0;
    }
    return vive_swr_matrix_layout(av_channel_layout_subset(layout, UINT64_MAX),
                                  layout->nb_channels, mapped, &sane) ? (int)sane : 0;
}

static int vive_build_matrix(const AVChannelLayout *in, const AVChannelLayout *out,
                             double center, double surround, double lfe, double maxval,
                             double volume, double *matrix, ptrdiff_t stride,
                             enum AVMatrixEncoding encoding)
{
    uint8_t map[64];
    uint64_t peak = 0, divisor, divide, multiply;
    uint64_t input = av_channel_layout_subset(in, UINT64_MAX);
    uint64_t output = av_channel_layout_subset(out, UINT64_MAX);
    for (int i = 0; i < 64; i++)
        map[i] = av_channel_layout_index_from_channel(in, i);
    for (int channel = 0; channel < 64; channel++) {
        int index = av_channel_layout_index_from_channel(out, channel);
        if (index >= 0 &&
            !vive_swr_matrix_row(map, sizeof(map), (uint8_t *)(matrix + stride*index),
                                 in->nb_channels * sizeof(double), input, output, channel,
                                 av_double2int(center), av_double2int(surround), av_double2int(lfe),
                                 encoding, HAVE_BIGENDIAN, peak, &peak))
            return AVERROR(EINVAL);
    }
    if (!vive_swr_matrix_gain(peak, av_double2int(maxval), av_double2int(volume),
                              &divisor, &divide, &multiply))
        return AVERROR(EINVAL);
    for (unsigned pass = 0; pass < 2; pass++) {
        if (!(pass ? multiply : divide))
            continue;
        for (int out_index = 0; out_index < SWR_CH_MAX; out_index++)
            if (!vive_swr_matrix_scale((uint8_t *)(matrix + stride*out_index),
                                       SWR_CH_MAX * sizeof(double),
                                       pass ? av_double2int(volume) : divisor, pass, HAVE_BIGENDIAN))
                return AVERROR(EINVAL);
    }
    return 0;
}

bool ff_vive_swr_lrintf(uint64_t bits, uint64_t *result)
{
    *result = (uint32_t)lrintf(av_int2float((uint32_t)bits));
    return true;
}

static unsigned vive_width(unsigned mode)
{
    return mode == SWR_MIX_S16 || mode == SWR_MIX_PACKED_S16 ? 2 : mode == SWR_MIX_DBL ? 8 : 4;
}

static uint64_t vive_coeff(const uint8_t *p, unsigned width)
{
    if (width == 2) {
        uint16_t value;
        memcpy(&value, p, sizeof(value));
        return value;
    }
    if (width == 4) {
        uint32_t value;
        memcpy(&value, p, sizeof(value));
        return value;
    }
    uint64_t value;
    memcpy(&value, p, sizeof(value));
    return value;
}

/* Dithering also borrows the two-input mix callback from SwrContext. */
static void vive_mix_pair(void *output, const void *a, const void *b, const void *coefficients,
                          integer ac, integer bc, integer len, unsigned mode, unsigned clip,
                          unsigned split, size_t group)
{
    const uint8_t *weights = coefficients;
    const unsigned width = vive_width(mode), cw = mode == SWR_MIX_DBL ? 8 : 4;
    const unsigned read = mode == SWR_MIX_PACKED_S16 ? 2 : cw;
    const uint64_t ca = vive_coeff(weights + ac*cw, read), cb = vive_coeff(weights + bc*cw, read);
    uint64_t scratch[64];
    for (integer pos = 0; pos < len;) {
        size_t count = FFMIN(len - pos, group);
        const uint8_t *ap = (const uint8_t *)a + pos*width, *bp = (const uint8_t *)b + pos*width;
        unsigned shift = mode == SWR_MIX_PACKED_S16 ? 1 : 0;
        bool ok = vive_swr_matrix_pair(ap, count*width, bp, count*width, (uint8_t *)scratch,
                                       sizeof(scratch), count, mode, ca, cb, split, HAVE_BIGENDIAN) &&
                  vive_swr_matrix_store((uint8_t *)scratch, sizeof(scratch), (uint8_t *)output + pos*width,
                                        count*width, count, mode, clip, shift, HAVE_BIGENDIAN);
        av_assert0(ok);
        pos += count;
    }
}

#define VIVE_PAIR(name, mode, clip, split, group) \
static void name(void *o, const void *a, const void *b, const void *c, integer ai, integer bi, integer n) \
{ vive_mix_pair(o, a, b, c, ai, bi, n, mode, clip, split, group); }
VIVE_PAIR(vive_pair_s16, SWR_MIX_S16, 0, 0, 64)
VIVE_PAIR(vive_pair_clip, SWR_MIX_S16, 1, 0, 64)
VIVE_PAIR(vive_pair_s32, SWR_MIX_S32, 0, 0, 64)
VIVE_PAIR(vive_pair_float, SWR_MIX_FLT, 0, 0, 64)
VIVE_PAIR(vive_pair_double, SWR_MIX_DBL, 0, 0, 64)
#if ARCH_X86 && HAVE_X86ASM
VIVE_PAIR(vive_pair_q16, SWR_MIX_PACKED_S16, 1, 1, 16)
VIVE_PAIR(vive_pair_float_sse, SWR_MIX_FLT, 0, 1, 8)
VIVE_PAIR(vive_pair_float_avx, SWR_MIX_FLT, 0, 1, 16)
#endif
#undef VIVE_PAIR

static int vive_prepare_matrix(SwrContext *s)
{
    static mix_2_1_func_type *const pairs[] = {
        vive_pair_s16, vive_pair_s32, vive_pair_float, vive_pair_double,
    };
    const int inputs = s->used_ch_layout.nb_channels, outputs = s->out.ch_count;
    const int stereo = !av_channel_layout_compare(&s->out_ch_layout, &(AVChannelLayout)AV_CHANNEL_LAYOUT_STEREO);
    const int surround =
        !av_channel_layout_compare(&s->in_ch_layout, &(AVChannelLayout)AV_CHANNEL_LAYOUT_5POINT1) ||
        !av_channel_layout_compare(&s->in_ch_layout, &(AVChannelLayout)AV_CHANNEL_LAYOUT_5POINT1_BACK) ? 6 :
        !av_channel_layout_compare(&s->in_ch_layout, &(AVChannelLayout)AV_CHANNEL_LAYOUT_7POINT1) ? 8 : 0;
    uint64_t shape, clip = 0;
    uint8_t shifts[SWR_CH_MAX];
    int mode;
    switch (s->midbuf.fmt) {
    case AV_SAMPLE_FMT_S16P: mode = SWR_MIX_S16; s->native_one.i = 32768; break;
    case AV_SAMPLE_FMT_S32P: mode = SWR_MIX_S32; s->native_one.i = 32768; break;
    case AV_SAMPLE_FMT_FLTP: mode = SWR_MIX_FLT; s->native_one.f = 1; break;
    case AV_SAMPLE_FMT_DBLP: mode = SWR_MIX_DBL; s->native_one.d = 1; break;
    default: return AVERROR(EINVAL);
    }
    const unsigned width = mode == SWR_MIX_DBL ? 8 : 4;
    s->native_matrix = av_calloc(inputs * outputs, width);
    if (!s->native_matrix) return AVERROR(ENOMEM);
    if (!vive_swr_matrix_shape((uint8_t *)s->matrix[0], sizeof(s->matrix[0]),
                               (uint8_t *)s->matrix[1], sizeof(s->matrix[1]),
                               stereo, surround, HAVE_BIGENDIAN, &shape))
        return AVERROR(EINVAL);
    for (int i = 0; i < SWR_CH_MAX; i++) {
        uint64_t shift;
        size_t count = i < outputs ? inputs : 0;
        uint8_t *native = count ? s->native_matrix + i*count*width : NULL;
        if (!vive_swr_matrix_prepare((const uint8_t *)s->matrix[i], sizeof(s->matrix[i]),
                                     s->matrix_ch[i], sizeof(s->matrix_ch[i]),
                                     (uint8_t *)s->matrix_flt[i], sizeof(s->matrix_flt[i]),
                                     native, count*width, count, mode, sizeof(long) < 8,
                                     HAVE_BIGENDIAN, clip, &clip, &shift) ||
            !vive_swr_matrix_plan((const uint8_t *)s->matrix[i], sizeof(s->matrix[i]),
                                  s->matrix_ch[i], sizeof(s->matrix_ch[i]), i,
                                  i < outputs ? shape : 0, HAVE_BIGENDIAN))
            return AVERROR(EINVAL);
        shifts[i] = shift;
    }
    s->mix_any_f = NULL;
    s->mix_1_1_simd = NULL;
    s->mix_2_1_simd = NULL;
    s->mix_2_1_f = clip ? vive_pair_clip : pairs[mode];
#if ARCH_X86 && HAVE_X86ASM
    /* Preserve the registered libswresample allocation sizes and ENOMEM exits,
     * including the packed representation when CPU flags disable its use. */
    if (mode == SWR_MIX_S16 || mode == SWR_MIX_FLT) {
        size_t row_bytes = (size_t)inputs * width;
        int flags = av_get_cpu_flags();
        s->native_simd_matrix = av_calloc(inputs * outputs, width);
        if (!s->native_simd_matrix) return AVERROR(ENOMEM);
        if (mode == SWR_MIX_S16) {
            for (int i = 0; i < outputs; i++)
                if (!vive_swr_matrix_pack(s->native_matrix + i*row_bytes, row_bytes,
                                          s->native_simd_matrix + i*row_bytes, row_bytes,
                                          shifts[i], HAVE_BIGENDIAN))
                    return AVERROR(EINVAL);
            s->native_simd_one.i16[0] = 16384;
            s->native_simd_one.i16[1] = 14;
            if (EXTERNAL_SSE2(flags)) s->mix_2_1_simd = vive_pair_q16;
        } else {
            memcpy(s->native_simd_matrix, s->native_matrix, outputs * row_bytes);
            s->native_simd_one.f = 1;
            if (EXTERNAL_SSE(flags)) s->mix_2_1_simd = vive_pair_float_sse;
            if (EXTERNAL_AVX_FAST(flags)) s->mix_2_1_simd = vive_pair_float_avx;
        }
    }
#endif
    return 0;
}

bool ff_vive_swr_route(uint64_t raw, uint64_t out, uint64_t *kind, uint64_t *count, uint64_t *shift)
{
    FFViveMixJob *job = (void *)(uintptr_t)raw;
    *count = job->s->matrix_ch[out][0];
    *kind = *count ? job->s->matrix_ch[out][1] : 0;
    *shift = 0;
    if (job->packed && job->mode == SWR_MIX_S16) {
        size_t offset = out * job->in->ch_count * 4 + 2;
        *shift = (uint16_t)(15 - vive_coeff(job->s->native_simd_matrix + offset, 2));
    }
    return true;
}

bool ff_vive_swr_silence(uint64_t raw, uint64_t out)
{
    FFViveMixJob *job = (void *)(uintptr_t)raw;
    memset(job->out->ch[out], 0, job->length * job->out->bps);
    return true;
}

bool ff_vive_swr_copy(uint64_t raw, uint64_t out)
{
    FFViveMixJob *job = (void *)(uintptr_t)raw;
    unsigned in = job->s->matrix_ch[out][1] & 63;
    memcpy(job->out->ch[out], job->in->ch[in], job->length * job->out->bps);
    return true;
}

bool ff_vive_swr_link(uint64_t raw, uint64_t out)
{
    FFViveMixJob *job = (void *)(uintptr_t)raw;
    job->out->ch[out] = job->in->ch[job->s->matrix_ch[out][1] & 63];
    return true;
}

typedef struct {
    const uint8_t *samples;
    uint64_t coefficient;
} FFViveMixPlane;

static FFViveMixPlane vive_get_plane(FFViveMixJob *job, unsigned out, unsigned entry,
                                     size_t offset, unsigned mode, unsigned generic)
{
    SwrContext *s = job->s;
    unsigned route = s->matrix_ch[out][entry + 1];
    unsigned in = route & 63, weight_row = route >> 7 ? 0 : out;
    const uint8_t *row = generic ?
        (mode == SWR_MIX_DBL ? (uint8_t *)s->matrix[out] : (uint8_t *)s->matrix32[out]) :
        (mode == SWR_MIX_PACKED_S16 ? s->native_simd_matrix : s->native_matrix) +
         weight_row * job->in->ch_count * job->width;
    return (FFViveMixPlane){job->in->ch[in] + offset * vive_width(mode),
                            vive_coeff(row + in * job->width, mode == SWR_MIX_PACKED_S16 ? 2 : job->width)};
}

bool ff_vive_swr_plane(uint64_t raw, uint64_t out, uint64_t entry, uint64_t off, uint64_t length,
                       uint64_t mode, uint64_t first, uint64_t generic, uint64_t contract)
{
    FFViveMixJob *job = (void *)(uintptr_t)raw;
    FFViveMixPlane plane = vive_get_plane(job, out, entry, off, mode, generic);
    return vive_swr_matrix_accumulate(plane.samples, length * vive_width(mode),
                                      (uint8_t *)job->tile[out & 1], sizeof(job->tile[0]), length,
                                      mode, plane.coefficient, first, contract, HAVE_BIGENDIAN);
}

bool ff_vive_swr_pair(uint64_t raw, uint64_t out, uint64_t off, uint64_t length,
                      uint64_t mode, uint64_t split)
{
    FFViveMixJob *job = (void *)(uintptr_t)raw;
    FFViveMixPlane a = vive_get_plane(job, out, 0, off, mode, 0);
    FFViveMixPlane b = vive_get_plane(job, out, 1, off, mode, 0);
    size_t bytes = length * vive_width(mode);
    return vive_swr_matrix_pair(a.samples, bytes, b.samples, bytes, (uint8_t *)job->tile[out & 1],
                                sizeof(job->tile[0]), length, mode, a.coefficient, b.coefficient,
                                split, HAVE_BIGENDIAN);
}

bool ff_vive_swr_share(uint64_t raw, uint64_t bytes)
{
    FFViveMixJob *job = (void *)(uintptr_t)raw;
    memcpy(job->tile[1], job->tile[0], bytes);
    return true;
}

bool ff_vive_swr_emit(uint64_t raw, uint64_t out, uint64_t off, uint64_t length,
                      uint64_t mode, uint64_t clip, uint64_t shift)
{
    FFViveMixJob *job = (void *)(uintptr_t)raw;
    unsigned width = vive_width(mode);
    return vive_swr_matrix_store((uint8_t *)job->tile[out & 1], sizeof(job->tile[0]),
                                 job->out->ch[out] + off * width, length * width,
                                 length, mode, clip, shift, HAVE_BIGENDIAN);
}

/* A shifted output plane can overwrite an input needed by the next sample,
 * or by the other stereo output in this tile. Lend no more samples than
 * that dependence distance. Exact plane reuse is handled by the row plan. */
static size_t vive_plane_window(const FFViveMixJob *job)
{
    size_t block = FF_ARRAY_ELEMS(job->tile[0]);
    size_t bytes = (size_t)job->length * job->out->bps;
    for (int o = 0; o < job->out->ch_count; o++) {
        uintptr_t dst = (uintptr_t)job->out->ch[o];
        for (int i = 0; i < job->in->ch_count; i++) {
            uintptr_t src = (uintptr_t)job->in->ch[i];
            size_t delta = src < dst ? dst - src : src - dst;
            if (delta && delta < bytes)
                block = FFMIN(block, FFMAX((size_t)1, delta / job->out->bps));
        }
    }
    return block;
}

static int vive_process_matrix(SwrContext *s, AudioData *out, AudioData *in, int len, int mustcopy)
{
    FFViveMixJob job = {.s = s, .in = in, .out = out, .length = len};
    job.mode = s->midbuf.fmt == AV_SAMPLE_FMT_S16P ? SWR_MIX_S16 :
               s->midbuf.fmt == AV_SAMPLE_FMT_S32P ? SWR_MIX_S32 :
               s->midbuf.fmt == AV_SAMPLE_FMT_FLTP ? SWR_MIX_FLT : SWR_MIX_DBL;
    job.width = job.mode == SWR_MIX_DBL ? 8 : 4;
#if ARCH_X86 && HAVE_X86ASM
    if (s->mix_2_1_simd)
        job.packed = s->mix_2_1_simd == vive_pair_float_sse ? 8 : 16;
#endif
    return vive_swr_matrix_process((uintptr_t)&job, out->ch_count, len, job.mode,
                                   s->mix_2_1_f == vive_pair_clip, mustcopy,
                                   vive_plane_window(&job), job.packed) ? 0 : AVERROR(EINVAL);
}
#endif
