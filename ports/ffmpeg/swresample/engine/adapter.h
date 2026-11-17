/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWR_ENGINE_ADAPTER_H
#define VIVE_SWR_ENGINE_ADAPTER_H
#include "api.h"

static int rebuild_filter_bank_with_compensation(ResampleContext *c);

static ResampleContext *engine_context(uint64_t ctx)
{
    return (ResampleContext *)(uintptr_t)ctx;
}

static AudioData *engine_audio(uint64_t audio)
{
    return (AudioData *)(uintptr_t)audio;
}

bool ff_swe_geometry(uint64_t ctx, uint64_t *taps, uint64_t *phases,
                     uint64_t *format, uint64_t *interpolate)
{
    const ResampleContext *c = engine_context(ctx);
    *taps = c->filter_length;
    *phases = c->phase_count;
    *format = c->format;
    *interpolate = c->linear;
    return true;
}

bool ff_swe_rates(uint64_t ctx, uint64_t *den, uint64_t *inc, uint64_t *step,
                  uint64_t *rem, uint64_t *ideal, uint64_t *distance)
{
    const ResampleContext *c = engine_context(ctx);
    *den = c->src_incr;
    *inc = c->dst_incr;
    *step = c->dst_incr_div;
    *rem = c->dst_incr_mod;
    *ideal = c->ideal_dst_incr;
    *distance = c->compensation_distance;
    return true;
}

bool ff_swe_position(uint64_t ctx, uint64_t *index, uint64_t *frac)
{
    const ResampleContext *c = engine_context(ctx);
    *index = c->index;
    *frac = c->frac;
    return true;
}

bool ff_swe_set_position(uint64_t ctx, uint64_t index, uint64_t frac)
{
    ResampleContext *c = engine_context(ctx);
    c->index = index;
    c->frac = frac;
    return true;
}

bool ff_swe_set_distance(uint64_t ctx, uint64_t distance)
{
    engine_context(ctx)->compensation_distance = distance;
    return true;
}

bool ff_swe_set_rate(uint64_t ctx, uint64_t distance, uint64_t inc, uint64_t step, uint64_t rem)
{
    ResampleContext *c = engine_context(ctx);
    c->compensation_distance = distance;
    c->dst_incr = inc;
    c->dst_incr_div = step;
    c->dst_incr_mod = rem;
    return true;
}

bool ff_swe_rebuild(uint64_t ctx, uint64_t *code)
{
    *code = rebuild_filter_bank_with_compensation(engine_context(ctx));
    return true;
}

bool ff_swe_layout(uint64_t ctx, uint64_t linear, uint64_t *layout)
{
    *layout = swri_vive_float_layout(engine_context(ctx), linear);
    return true;
}

bool ff_swe_planes(uint64_t audio, uint64_t *channels, uint64_t *capacity)
{
    *channels = engine_audio(audio)->ch_count;
    *capacity = engine_audio(audio)->count;
    return true;
}

bool ff_swe_point(uint64_t ctx, uint64_t dst, uint64_t src, uint64_t ch,
                  uint64_t available, uint64_t target,
                  uint64_t *done, uint64_t *used, uint64_t *next, uint64_t *tail)
{
    const ResampleContext *c = engine_context(ctx);
    const size_t unit = c->felem_size;
    return vive_swr_point(engine_audio(src)->ch[ch], available * unit,
                          engine_audio(dst)->ch[ch], target * unit, available, target, unit,
                          c->index, c->frac, c->src_incr, c->dst_incr, done, used, next, tail);
}

/* Bridge a scoped byte view of each raw plane and the coefficient bank.
 * The bank contains one extra row for interpolation. */
#define SWE_FIR_VIEWS \
    engine_audio(src)->ch[ch], available * unit, c->filter_bank, \
    (size_t)c->filter_alloc * (c->phase_count + 1U) * unit, \
    engine_audio(dst)->ch[ch], count * unit
#define SWE_FIR_CLOCK \
    count, c->filter_length, c->filter_alloc, c->phase_count, c->index, c->frac, \
    c->src_incr, c->dst_incr_div, c->dst_incr_mod, linear, HAVE_BIGENDIAN, unit, logical

bool ff_swe_integer(uint64_t ctx, uint64_t dst, uint64_t src, uint64_t ch,
                    uint64_t available, uint64_t count, uint64_t linear, uint64_t logical,
                    uint64_t *used, uint64_t *next, uint64_t *tail)
{
    const ResampleContext *c = engine_context(ctx);
    const size_t unit = c->felem_size;
    return vive_swr_fir_integer(SWE_FIR_VIEWS, SWE_FIR_CLOCK, used, next, tail);
}

bool ff_swe_float(uint64_t ctx, uint64_t dst, uint64_t src, uint64_t ch,
                  uint64_t available, uint64_t count, uint64_t linear, uint64_t logical,
                  uint64_t layout, uint64_t *used, uint64_t *next, uint64_t *tail)
{
    const ResampleContext *c = engine_context(ctx);
    const size_t unit = c->felem_size;
    return vive_swr_fir_float(SWE_FIR_VIEWS, SWE_FIR_CLOCK, layout, used, next, tail);
}
#undef SWE_FIR_CLOCK
#undef SWE_FIR_VIEWS

bool ff_swe_read_count(uint64_t addr, uint64_t *value)
{
    *value = *(const int *)(uintptr_t)addr;
    return true;
}

bool ff_swe_write_count(uint64_t addr, uint64_t value)
{
    *(int *)(uintptr_t)addr = value;
    return true;
}

bool ff_swe_reserve(uint64_t audio, uint64_t samples, uint64_t *code)
{
    *code = swri_realloc_audio(engine_audio(audio), samples);
    return true;
}

bool ff_swe_copy(uint64_t dst, uint64_t src, uint64_t ch, uint64_t offset, uint64_t samples)
{
    const size_t unit = engine_audio(dst)->bps;
    const size_t size = samples * unit;
    return vive_swr_engine_copy(engine_audio(src)->ch[ch], size,
                                engine_audio(dst)->ch[ch] + offset * unit, size);
}

bool ff_swe_reflect(uint64_t audio, uint64_t ch, uint64_t extent, uint64_t center,
                    uint64_t samples, uint64_t startup)
{
    const size_t unit = engine_audio(audio)->bps;
    return vive_swr_reflect(engine_audio(audio)->ch[ch], extent * unit, center, samples, unit, startup);
}
#endif
