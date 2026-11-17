/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AFIR_KERNELS_H
#define VIVE_AFIR_KERNELS_H
#include "afir_kernels_api.h"
#include "libavutil/cpu.h"
#if ARCH_X86 && HAVE_X86ASM
#include "libavutil/x86/cpu.h"
#endif

typedef struct AfKernel {
    AVFilterContext *ctx;
    AudioFIRContext *s;
    AVFrame *out;
    int ir, width, mode;
} AfKernel;

static int afk_mode(const AudioFIRContext *s)
{
    if (s->format == AV_SAMPLE_FMT_FLTP) {
#if ARCH_X86 && HAVE_X86ASM
        const int flags = av_get_cpu_flags();
        if (EXTERNAL_FMA3_FAST(flags)) return 2;
        if (EXTERNAL_AVX_FAST(flags) || EXTERNAL_SSE3(flags)) return 1;
#elif ARCH_RISCV && HAVE_RVV
        const int flags = av_get_cpu_flags();
        if ((flags & AV_CPU_FLAG_RVV_F64) && (flags & AV_CPU_FLAG_RVB)) return 3;
#endif
    }
    return 0;
}

static AfKernel *afk(uint64_t h) { return (AfKernel *)(uintptr_t)h; }
static AudioFIRSegment *afk_seg(uint64_t p) { return (AudioFIRSegment *)(uintptr_t)p; }

static uint8_t *afk_plane(AfKernel *k, AudioFIRSegment *s, uint64_t id, uint64_t ch, uint64_t sample)
{
    AVFrame *f;
    switch (id) {
    case 0: f = k->s->in; break;
    case 1: f = k->out; break;
    case 2: case 3: f = k->s->fadein[id - 2]; break;
    case 4: case 5: f = k->s->xfade[id - 4]; break;
    case 6: f = s->input; break;
    case 7: f = s->output; break;
    case 8: f = s->sumin; break;
    case 9: f = s->sumout; break;
    case 10: f = s->blockout; break;
    case 11: f = s->buffer; break;
    case 12: f = s->tempin; break;
    case 13: f = s->tempout; break;
    case 14: f = s->coeff; break;
    default: f = k->s->norm_ir[k->ir]; break;
    }
    return f->extended_data[ch] + sample * k->width;
}

static bool afk_ir_gain(AVFilterContext *ctx, int ir, int channel, int source_channel, int taps, double *gain)
{
    AudioFIRContext *s = ctx->priv;
    const uint8_t *data = s->ir[ir]->extended_data[source_channel];
    uint64_t bits;
    if (s->format == AV_SAMPLE_FMT_FLTP) {
        if (!vive_afir_gain_f32(data, (size_t)taps*4, taps, av_float2int(s->ir_norm), HAVE_BIGENDIAN, &bits)) return false;
        *gain = av_int2float(bits);
    } else {
        if (!vive_afir_gain_f64(data, (size_t)taps*8, taps, av_float2int(s->ir_norm), HAVE_BIGENDIAN, &bits)) return false;
        *gain = av_int2double(bits);
    }
    return true;
}

static bool afk_ir_scale(AVFilterContext *ctx, int ir, int channel, int taps, double gain)
{
    AudioFIRContext *s = ctx->priv;
    uint8_t *data = s->norm_ir[ir]->extended_data[channel];
    uint64_t changed, value;
    double applied;
    if (s->format == AV_SAMPLE_FMT_FLTP) {
        if (!vive_afir_scale_f32(data, (size_t)taps*4, av_float2int((float)gain),
                                 av_float2int(s->ir_gain), HAVE_BIGENDIAN, &changed, &value)) return false;
        applied = av_int2float(value);
    } else {
        if (!vive_afir_scale_f64(data, (size_t)taps*8, av_double2int(gain),
                                 av_float2int(s->ir_gain), HAVE_BIGENDIAN, &changed, &value)) return false;
        applied = av_int2double(value);
    }
    if (changed) av_log(ctx, AV_LOG_DEBUG, "ch%d gain %f\n", channel, applied);
    return true;
}

bool afk_lane_alignment(uint64_t h, uint64_t *lanes) { *lanes = afk(h)->width; return true; }
bool afk_loading(uint64_t h, uint64_t ch, uint64_t *value) { *value = afk(h)->s->loading[ch]; return true; }
bool afk_save_loading(uint64_t h, uint64_t ch, uint64_t value) { afk(h)->s->loading[ch] = value; return true; }
bool afk_segments(uint64_t h, uint64_t ir, uint64_t *count, uint64_t *limit)
{
    *count = afk(h)->s->nb_segments[ir];
    *limit = afk(h)->s->max_offset[ir];
    return true;
}
bool afk_segment(uint64_t h, uint64_t ir, uint64_t n, uint64_t *p)
{
    *p = (uintptr_t)&afk(h)->s->seg[ir][n];
    return true;
}
bool afk_geometry(uint64_t p, uint64_t ch, uint64_t *ring, uint64_t *phase, uint64_t *parts,
                  uint64_t *part, uint64_t *input, uint64_t *offset, uint64_t *block,
                  uint64_t *coefficients, uint64_t *fft)
{
    AudioFIRSegment *s = afk_seg(p);
    *ring = s->part_index[ch]; *phase = s->output_offset[ch]; *parts = s->nb_partitions;
    *part = s->part_size; *input = s->input_size; *offset = s->input_offset;
    *block = s->block_size; *coefficients = s->coeff_size; *fft = s->fft_length;
    return true;
}
bool afk_save_segment(uint64_t p, uint64_t ch, uint64_t ring, uint64_t phase)
{
    afk_seg(p)->part_index[ch] = ring;
    afk_seg(p)->output_offset[ch] = phase;
    return true;
}

bool afk_copy(uint64_t h, uint64_t p, uint64_t ch, uint64_t dst, uint64_t off, uint64_t src, uint64_t start, uint64_t count)
{
    AfKernel *k = afk(h);
    AudioFIRSegment *s = afk_seg(p);
    size_t bytes = count * k->width;
    return vive_afir_copy(afk_plane(k,s,src,ch,start), bytes, afk_plane(k,s,dst,ch,off), bytes);
}
bool afk_zero(uint64_t h, uint64_t p, uint64_t ch, uint64_t dst, uint64_t off, uint64_t count)
{
    AfKernel *k = afk(h);
    return vive_afir_zero(afk_plane(k,afk_seg(p),dst,ch,off),count*k->width);
}
bool afk_shift(uint64_t h, uint64_t p, uint64_t ch, uint64_t skip, uint64_t count)
{
    AfKernel *k = afk(h);
    return vive_afir_shift(afk_plane(k,afk_seg(p),6,ch,0),count*k->width,skip*k->width);
}
bool afk_input(uint64_t h, uint64_t p, uint64_t ch, uint64_t off, uint64_t start, uint64_t count)
{
    AfKernel *k = afk(h);
    size_t bytes = count * k->width;
    return (k->width == 4 ? vive_afir_input_f32 : vive_afir_input_f64)(
        afk_plane(k,NULL,0,ch,start),bytes,afk_plane(k,afk_seg(p),6,ch,off),bytes,av_float2int(k->s->dry_gain),HAVE_BIGENDIAN);
}
bool afk_output(uint64_t h, uint64_t ch, uint64_t dst, uint64_t off, uint64_t count)
{
    AfKernel *k = afk(h);
    return (k->width == 4 ? vive_afir_output_f32 : vive_afir_output_f64)(
        afk_plane(k,NULL,dst,ch,off),count*k->width,av_float2int(k->s->wet_gain),HAVE_BIGENDIAN);
}
bool afk_add(uint64_t h, uint64_t p, uint64_t ch, uint64_t dst, uint64_t off, uint64_t src, uint64_t start, uint64_t count)
{
    AfKernel *k = afk(h);
    AudioFIRSegment *s = afk_seg(p);
    size_t bytes = count * k->width;
    return (k->width == 4 ? vive_afir_add_f32 : vive_afir_add_f64)(
        afk_plane(k,s,src,ch,start),bytes,afk_plane(k,s,dst,ch,off),bytes,HAVE_BIGENDIAN);
}
bool afk_blend(uint64_t h, uint64_t ch, uint64_t dst, uint64_t off, uint64_t a, uint64_t start, uint64_t b, uint64_t begin, uint64_t count)
{
    AfKernel *k = afk(h);
    size_t bytes = count * k->width;
    return (k->width == 4 ? vive_afir_blend_f32 : vive_afir_blend_f64)(
        afk_plane(k,NULL,5,ch,0),bytes,afk_plane(k,NULL,a,ch,start),bytes,
        afk_plane(k,NULL,4,ch,0),bytes,afk_plane(k,NULL,b,ch,begin),bytes,
        afk_plane(k,NULL,dst,ch,off),bytes,HAVE_BIGENDIAN);
}
bool afk_multiply(uint64_t h, uint64_t p, uint64_t ch, uint64_t input, uint64_t coeff, uint64_t bins)
{
    AfKernel *k = afk(h);
    AudioFIRSegment *s = afk_seg(p);
    size_t bytes = (bins*2 + 1) * k->width;
    return (k->width == 4 ? vive_afir_multiply_f32 : vive_afir_multiply_f64)(
        afk_plane(k,s,10,ch,input),bytes,afk_plane(k,s,14,ch,coeff),bytes,afk_plane(k,s,8,ch,0),bytes,
        bins,k->mode,HAVE_BIGENDIAN);
}

bool afk_transform(uint64_t h, uint64_t p, uint64_t ch, uint64_t kind, uint64_t off)
{
    AfKernel *k = afk(h);
    AudioFIRSegment *s = afk_seg(p);
    if (!kind)
        s->tx_fn(s->tx[ch], afk_plane(k,s,10,ch,off), s->tempin->extended_data[ch], k->width);
    else if (kind == 1)
        s->itx_fn(s->itx[ch], s->sumout->extended_data[ch], s->sumin->extended_data[ch], 2*k->width);
    else
        s->ctx_fn(s->ctx[ch], s->tempout->extended_data[ch], s->tempin->extended_data[ch], k->width);
    return true;
}
bool afk_report_coeff(uint64_t h, uint64_t p, uint64_t ch)
{
    AVFilterContext *ctx = afk(h)->ctx;
    AudioFIRSegment *s = afk_seg(p);
    av_log(ctx, AV_LOG_DEBUG, "channel: %d\n", (int)ch);
    av_log(ctx, AV_LOG_DEBUG, "nb_partitions: %d\n", s->nb_partitions);
    av_log(ctx, AV_LOG_DEBUG, "partition size: %d\n", s->part_size);
    av_log(ctx, AV_LOG_DEBUG, "block size: %d\n", s->block_size);
    av_log(ctx, AV_LOG_DEBUG, "fft_length: %d\n", s->fft_length);
    av_log(ctx, AV_LOG_DEBUG, "coeff_size: %d\n", s->coeff_size);
    av_log(ctx, AV_LOG_DEBUG, "input_size: %d\n", s->input_size);
    av_log(ctx, AV_LOG_DEBUG, "input_offset: %d\n", s->input_offset);
    return true;
}

static bool afk_convert_partition(AVFilterContext *ctx, int ir, int ch, AudioFIRSegment *seg, int partition)
{
    AudioFIRContext *s = ctx->priv;
    AfKernel k = { ctx, s, NULL, ir, s->format == AV_SAMPLE_FMT_FLTP ? 4 : 8, 0 };
    return vive_afir_partition((uintptr_t)&k, (uintptr_t)seg, ch, partition, s->nb_taps[ir]);
}

static int fir_channels(AVFilterContext *ctx, void *arg, int jobnr, int nb_jobs)
{
    AudioFIRContext *s = ctx->priv;
    AVFrame *out = arg;
    AfKernel k = { ctx, s, out, 0, s->format == AV_SAMPLE_FMT_FLTP ? 4 : 8, afk_mode(s) };
    return vive_afir_channels((uintptr_t)&k, out->ch_layout.nb_channels, jobnr, nb_jobs, out->nb_samples,
                              s->min_part_size, s->prev_selir, s->selir, ctx->is_disabled, s->prev_is_disabled,
                              av_float2int(s->dry_gain), av_float2int(s->wet_gain)) ? 0 : AVERROR_BUG;
}
#endif
