/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg afir, Copyright (c) 2017 Paul B Mahol. */
#ifndef VIVE_AFIR_SEGMENTS_H
#define VIVE_AFIR_SEGMENTS_H
#include "afir_segments_api.h"
#include "libavutil/intfloat.h"

static AudioFIRSegment *afs_segment(uint64_t raw) { return (AudioFIRSegment *)(uintptr_t)raw; }
bool vafs_limits(uint64_t h, uint64_t *minp, uint64_t *maxp, uint64_t *align)
{
    AudioFIRContext *s = af_state(h);
    *minp = s->minp; *maxp = s->maxp; *align = av_cpu_max_align();
    return true;
}
bool vafs_maxp(uint64_t h, uint64_t n) { af_state(h)->maxp = n; return true; }
bool vafs_slot(uint64_t h, uint64_t ir, uint64_t index, uint64_t *raw)
{
    *raw = (uintptr_t)&af_state(h)->seg[ir][index];
    return true;
}
bool vafs_publish(uint64_t h, uint64_t ir, uint64_t count, uint64_t covered)
{
    AudioFIRContext *s = af_state(h);
    s->nb_segments[ir] = count;
    s->max_offset[ir] = covered;
    return true;
}
bool vafs_shape(uint64_t raw, uint64_t fft, uint64_t part, uint64_t coeff, uint64_t block,
                uint64_t parts, uint64_t input, uint64_t offset)
{
    AudioFIRSegment *s = afs_segment(raw);
    s->fft_length = fft;
    s->part_size = part;
    s->coeff_size = coeff;
    s->block_size = block;
    s->nb_partitions = parts;
    s->input_size = input;
    s->input_offset = offset;
    return true;
}
typedef struct AFIRTransformSlot {
    AVTXContext ***contexts;
    av_tx_fn *fn;
} AFIRTransformSlot;

static AFIRTransformSlot afs_transform(AudioFIRSegment *s, uint64_t role)
{
    switch (role) {
    case 0: return (AFIRTransformSlot){ &s->ctx, &s->ctx_fn };
    case 1: return (AFIRTransformSlot){ &s->tx, &s->tx_fn };
    default: return (AFIRTransformSlot){ &s->itx, &s->itx_fn };
    }
}
bool vafs_alloc_transforms(uint64_t raw, uint64_t role, uint64_t n)
{
    AVTXContext ***p = afs_transform(afs_segment(raw), role).contexts;
    *p = av_calloc(n, sizeof(**p));
    return *p != NULL;
}
bool vafs_has_transforms(uint64_t raw, uint64_t role, uint64_t *yes)
{
    *yes = *afs_transform(afs_segment(raw), role).contexts != NULL;
    return true;
}
bool vafs_open_transform(uint64_t raw, uint64_t role, uint64_t ch, uint64_t n, uint64_t wide,
                         uint64_t bits, uint64_t *rc)
{
    AFIRTransformSlot tx = afs_transform(afs_segment(raw), role);
    AVTXContext **cell = &(*tx.contexts)[ch];
    if (wide) {
        double scale = av_int2double(bits);
        *rc = av_tx_init(cell, tx.fn, AV_TX_DOUBLE_RDFT, role == 2, n, &scale, 0);
    } else {
        float scale = av_int2float((uint32_t)bits);
        *rc = av_tx_init(cell, tx.fn, AV_TX_FLOAT_RDFT, role == 2, n, &scale, 0);
    }
    return true;
}
bool vafs_close_transform(uint64_t seg, uint64_t role, uint64_t ch)
{
    av_tx_uninit(&(*afs_transform(afs_segment(seg), role).contexts)[ch]);
    return true;
}
bool vafs_free_transforms(uint64_t seg, uint64_t role) { av_freep(afs_transform(afs_segment(seg), role).contexts); return true; }
#define AFS_CURSOR(name) \
bool vafs_alloc_##name(uint64_t raw, uint64_t channels) \
{ AudioFIRSegment *s = afs_segment(raw); s->name = av_calloc(channels, sizeof(*s->name)); return s->name != NULL; } \
bool vafs_free_##name(uint64_t raw) { av_freep(&afs_segment(raw)->name); return true; }
AFS_CURSOR(part_index)
AFS_CURSOR(output_offset)
#undef AFS_CURSOR
bool vafs_reset(uint64_t raw) { afs_segment(raw)->input_size = 0; return true; }

#define AFS_FRAME(name) \
bool vafs_alloc_##name(uint64_t h, uint64_t raw, uint64_t samples) \
{ AudioFIRSegment *s = afs_segment(raw); s->name = ff_get_audio_buffer(af_ctx(h)->inputs[0], samples); return s->name != NULL; } \
bool vafs_free_##name(uint64_t raw) { av_frame_free(&afs_segment(raw)->name); return true; }
AFS_FRAME(sumin)
AFS_FRAME(sumout)
AFS_FRAME(blockout)
AFS_FRAME(tempin)
AFS_FRAME(tempout)
AFS_FRAME(buffer)
AFS_FRAME(input)
AFS_FRAME(output)
AFS_FRAME(coeff)
#undef AFS_FRAME

bool vafc_state(uint64_t h, uint64_t ir, uint64_t *taps, uint64_t *segments, uint64_t *channels,
                uint64_t *wide, uint64_t *mono, uint64_t *linked, uint64_t *length)
{
    AudioFIRContext *s = af_state(h);
    *taps = s->nb_taps[ir]; *segments = s->nb_segments[ir]; *channels = s->nb_channels;
    *wide = s->format == AV_SAMPLE_FMT_DBLP; *mono = s->one2many;
    *linked = s->ir_link != 0.f; *length = av_float2int(s->length);
    return true;
}
bool vafc_queued(uint64_t h, uint64_t ir, uint64_t *n)
{ *n = ff_inlink_queued_samples(af_ctx(h)->inputs[ir + 1]); return true; }
bool vafc_taps(uint64_t h, uint64_t ir, uint64_t n) { af_state(h)->nb_taps[ir] = n; return true; }
bool vafc_loaded(uint64_t h, uint64_t ir, uint64_t *yes) { *yes = af_state(h)->ir[ir] != NULL; return true; }
bool vafc_consume(uint64_t h, uint64_t ir, uint64_t n, uint64_t *rc)
{
    *rc = ff_inlink_consume_samples(af_ctx(h)->inputs[ir + 1], n, n, &af_state(h)->ir[ir]);
    return true;
}
bool vafc_lengths(uint64_t h, uint64_t ir, uint64_t *taps, uint64_t *capacity)
{
    AudioFIRContext *s = af_state(h);
    *taps = s->ir[ir]->nb_samples;
    *capacity = s->norm_ir[ir] ? s->norm_ir[ir]->nb_samples : 0;
    return true;
}
bool vafc_free_normal(uint64_t h, uint64_t ir) { av_frame_free(&af_state(h)->norm_ir[ir]); return true; }
bool vafc_alloc_normal(uint64_t h, uint64_t ir, uint64_t samples)
{
    AudioFIRContext *s = af_state(h);
    s->norm_ir[ir] = ff_get_audio_buffer(af_ctx(h)->inputs[0], samples);
    return s->norm_ir[ir] != NULL;
}
bool vafc_report(uint64_t h, uint64_t ir)
{
    AudioFIRContext *s = af_state(h);
    av_log(af_ctx(h), AV_LOG_DEBUG, "nb_taps: %d\n", s->ir[ir]->nb_samples);
    av_log(af_ctx(h), AV_LOG_DEBUG, "nb_segments: %d\n", s->nb_segments[ir]);
    return true;
}
bool vafc_measure(uint64_t h, uint64_t ir, uint64_t ch, uint64_t source, uint64_t taps)
{ return afk_ir_gain(af_ctx(h), ir, ch, source, taps, &af_state(h)->ch_gain[ch]); }
bool vafc_gain(uint64_t h, uint64_t ch, uint64_t wide, uint64_t *bits)
{
    double gain = af_state(h)->ch_gain[ch];
    *bits = wide ? av_double2int(gain) : av_float2int((float)gain);
    return true;
}
bool vafc_set_gain(uint64_t h, uint64_t ch, uint64_t wide, uint64_t bits)
{
    af_state(h)->ch_gain[ch] = wide ? av_int2double(bits) : (double)av_int2float((uint32_t)bits);
    return true;
}
bool vafc_prepare(uint64_t h, uint64_t ir, uint64_t ch, uint64_t source, uint64_t taps, uint64_t keep, uint64_t wide)
{
    AudioFIRContext *s = af_state(h);
    size_t width = wide ? sizeof(double) : sizeof(float);
    if (!vive_afir_copy_taps(s->ir[ir]->extended_data[source], taps * width,
                             s->norm_ir[ir]->extended_data[ch], s->norm_ir[ir]->nb_samples * width,
                             taps, keep, width))
        return false;
    return afk_ir_scale(af_ctx(h), ir, ch, taps, s->ch_gain[ch]);
}
bool vafc_segments(uint64_t h, uint64_t ir, uint64_t *n) { *n = af_state(h)->nb_segments[ir]; return true; }
bool vafc_segment(uint64_t h, uint64_t ir, uint64_t i, uint64_t *raw, uint64_t *parts,
                  uint64_t *bins, uint64_t *ready)
{
    AudioFIRSegment *s = &af_state(h)->seg[ir][i];
    *raw = (uintptr_t)s; *parts = s->nb_partitions; *bins = s->coeff_size; *ready = s->coeff != NULL;
    return true;
}
bool vafc_transform(uint64_t h, uint64_t ir, uint64_t ch, uint64_t raw, uint64_t part)
{ return afk_convert_partition(af_ctx(h), ir, ch, afs_segment(raw), part); }
bool vafc_ready(uint64_t h, uint64_t ir) { af_state(h)->have_coeffs[ir] = 1; return true; }

static int convert_coeffs(AVFilterContext *ctx, int ir)
{
    uint64_t status;
    return vive_afir_convert_coeffs((uintptr_t)ctx, ir, AVERROR(EINVAL), AVERROR(ENOMEM), AVERROR_BUG, &status)
           ? (int)(int64_t)status : AVERROR_BUG;
}
static void uninit_segment(AVFilterContext *ctx, AudioFIRSegment *seg)
{
    vive_afir_segment_free((uintptr_t)seg, ((AudioFIRContext *)ctx->priv)->nb_channels);
}
#endif
