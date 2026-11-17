/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_FF1_SYNTAX_LOCAL
#include VIVE_FF1_SYNTAX_LOCAL
#else
#include "ffv1_syntax.h"
#endif
#include "format_adapter.h"

static inline FFV1Context *ff1_context(uint64_t handle)
{
    return (FFV1Context *)(uintptr_t)handle;
}
static inline RangeCoder *ff1_reader(uint64_t handle)
{
    return (RangeCoder *)(uintptr_t)handle;
}

bool ff_vive_ff1_bit(uint64_t reader, uint8_t *states, size_t n, uint64_t at, uint64_t *out)
{
    *out = get_rac(ff1_reader(reader), states + at);
    return true;
}

int ff_ffv1_get_symbol(RangeCoder *c, uint8_t *state, int is_signed)
{
    uint64_t out;
    av_assert0(vive_ff1_symbol((uintptr_t)c, state, CONTEXT_SIZE, 0, is_signed,
                               (uint32_t)AVERROR_INVALIDDATA, &out));
    return (int32_t)out;
}

int ff_ffv1_read_quant_tables(RangeCoder *c, int16_t quant[MAX_CONTEXT_INPUTS][256])
{
    uint8_t model[CONTEXT_SIZE];
    uint64_t count;
    av_assert0(vive_ff1_quantizer((uintptr_t)c, model, sizeof(model), (uint8_t *)quant,
                                 MAX_CONTEXT_INPUTS * sizeof(*quant), HAVE_BIGENDIAN,
                                 (uint32_t)AVERROR_INVALIDDATA, &count));
    return (int32_t)count;
}

bool ff_vive_ff1_transition_table(uint64_t ctx, uint64_t reader, uint8_t *bank, size_t n,
                                  uint64_t custom, uint64_t strict, uint64_t invalid, uint64_t *status, uint64_t *bad)
{
    FFV1Context *f = ff1_context(ctx);
    RangeCoder *c = ff1_reader(reader);
    uint8_t defaults[512];
    return vive_ff1_transitions(reader, bank, n, f->state_transition, sizeof(f->state_transition),
                                c->one_state, sizeof(c->one_state), defaults, sizeof(defaults),
                                custom, strict, invalid, status, bad);
}

#define FF1_SET(name, field) \
bool ff_vive_ff1_##name(uint64_t ctx, uint64_t value) \
{ \
    ff1_context(ctx)->field = (uint32_t)value; \
    return true; \
}

FF1_SET(version, version)
FF1_SET(micro, micro_version)
FF1_SET(combined, combined_version)
FF1_SET(coder, ac)
FF1_SET(tables, quant_table_count)
FF1_SET(ec, ec)
FF1_SET(set_reference, crcref)
FF1_SET(intra, intra)
FF1_SET(float, flt)
#undef FF1_SET

bool ff_vive_ff1_trim(uint64_t reader, uint64_t n)
{
    RangeCoder *c = ff1_reader(reader);
    c->bytestream_end = (uint8_t *)((uintptr_t)c->bytestream_end - n);
    return true;
}

bool ff_vive_ff1_set_layout(uint64_t ctx, uint64_t color, uint64_t depth, uint64_t chroma,
                            uint64_t h, uint64_t v, uint64_t alpha, uint64_t planes)
{
    FFV1Context *f = ff1_context(ctx);
    f->colorspace = (int32_t)color;
    f->avctx->bits_per_raw_sample = (int32_t)depth;
    f->chroma_planes = (int32_t)chroma;
    f->chroma_h_shift = (int32_t)h;
    f->chroma_v_shift = (int32_t)v;
    f->transparency = (int32_t)alpha;
    f->plane_count = (int32_t)planes;
    return true;
}

bool ff_vive_ff1_old_layout(uint64_t ctx, uint64_t *color, uint64_t *depth, uint64_t *chroma,
                            uint64_t *h, uint64_t *v, uint64_t *alpha, uint64_t *planes, uint64_t *skip)
{
    const FFV1Context *f = ff1_context(ctx);
    *color = (uint32_t)f->colorspace;
    *depth = (uint32_t)f->avctx->bits_per_raw_sample;
    *chroma = (uint32_t)f->chroma_planes;
    *h = (uint32_t)f->chroma_h_shift;
    *v = (uint32_t)f->chroma_v_shift;
    *alpha = (uint32_t)f->transparency;
    *planes = (uint32_t)f->plane_count;
    *skip = (uint32_t)f->avctx->skip_alpha;
    return true;
}

bool ff_vive_ff1_slices(uint64_t ctx, uint64_t x, uint64_t y)
{
    FFV1Context *f = ff1_context(ctx);
    f->num_h_slices = (int32_t)x;
    f->num_v_slices = (int32_t)y;
    return true;
}

bool ff_vive_ff1_read_table(uint64_t ctx, uint64_t reader, uint64_t i, uint64_t *number)
{
    FFV1Context *f = ff1_context(ctx);
    f->context_count[i] = ff_ffv1_read_quant_tables(ff1_reader(reader), f->quant_tables[i]);
    *number = (uint32_t)f->context_count[i];
    return true;
}

bool ff_vive_ff1_alloc(uint64_t ctx, uint64_t *status)
{
    *status = (uint32_t)ff_ffv1_allocate_initial_states(ff1_context(ctx));
    return true;
}

bool ff_vive_ff1_set_initial(uint64_t ctx, uint64_t reader, uint64_t i,
                             uint8_t *model, size_t n, uint64_t invalid)
{
    FFV1Context *f = ff1_context(ctx);
    return vive_ff1_initial_values(reader, model, n, (uint8_t *)f->initial_states[i],
                                   f->context_count[i] * sizeof(*f->initial_states[i]), f->context_count[i], invalid);
}

bool ff_vive_ff1_crc_reference(uint64_t ctx, uint64_t *ref)
{
    *ref = ff1_context(ctx)->crcref;
    return true;
}

bool ff_vive_ff1_format(uint64_t ctx, uint64_t *status)
{
    *status = (uint32_t)ff_vive_ff1_set_format(ff1_context(ctx));
    return true;
}

bool ff_vive_ff1_note(uint64_t ctx, uint64_t message, uint64_t a, uint64_t b)
{
    static const char *const text[] = {
        "Invalid version in global header\n", "unsupported version %d\n",
        "chroma shift parameters %d %d are invalid\n", "slice count invalid\n", "slice count unsupported\n",
        "quant table count %d is invalid\n", "read_quant_table error\n", "invalid version %d in ver01 header\n",
        "invalid state transition %d\n", "Invalid change of global parameters\n",
    };
    av_log(ff1_context(ctx)->avctx, AV_LOG_ERROR, text[message], (int32_t)a, (int32_t)b);
    return true;
}

bool ff_vive_ff1_bad_crc(uint64_t ctx, uint64_t value)
{
    av_log(ff1_context(ctx)->avctx, AV_LOG_ERROR, "CRC mismatch %X!\n", (unsigned)value);
    return true;
}

bool ff_vive_ff1_report(uint64_t ctx, uint64_t crc)
{
    const FFV1Context *f = ff1_context(ctx);
    av_log(f->avctx, AV_LOG_DEBUG,
           "global: ver:%d.%d, coder:%d, colorspace: %d bpr:%d chroma:%d(%d:%d), alpha:%d slices:%dx%d qtabs:%d ec:%d intra:%d CRC:0x%08X\n",
           f->version, f->micro_version, f->ac, f->colorspace, f->avctx->bits_per_raw_sample,
           f->chroma_planes, f->chroma_h_shift, f->chroma_v_shift, f->transparency,
           f->num_h_slices, f->num_v_slices, f->quant_table_count, f->ec, f->intra, (unsigned)crc);
    return true;
}

int ff_ffv1_read_extra_header(FFV1Context *f)
{
    RangeCoder c;
    uint8_t bank[CONTEXT_SIZE], models[32][CONTEXT_SIZE];
    uint64_t result;
    ff_init_range_decoder(&c, f->avctx->extradata, f->avctx->extradata_size);
    ff_build_rac_states(&c, 0.05 * (1LL << 32), 256 - 8);
    av_assert0(vive_ff1_extra((uintptr_t)f, (uintptr_t)&c, f->avctx->extradata, f->avctx->extradata_size,
                             bank, sizeof(bank), models[0], sizeof(models), (uint32_t)f->width, (uint32_t)f->height,
                             MAX_SLICES, MAX_QUANT_TABLES, f->avctx->debug & FF_DEBUG_PICT_INFO,
                             (uint32_t)AVERROR_INVALIDDATA, (uint32_t)AVERROR_PATCHWELCOME, &result));
    return (int32_t)result;
}

int ff_ffv1_parse_header(FFV1Context *f, RangeCoder *c, uint8_t *states)
{
    uint64_t result;
    av_assert0(vive_ff1_frame((uintptr_t)f, (uintptr_t)c, states, CONTEXT_SIZE, (uint32_t)f->version,
                             (uint32_t)AVERROR_INVALIDDATA, &result));
    return (int32_t)result;
}
