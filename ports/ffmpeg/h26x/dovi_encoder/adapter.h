/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DOVI_ENCODER_ADAPTER_H
#define VIVE_DOVI_ENCODER_ADAPTER_H
#include "vive_dovi_encoder.h"
#include "vive_dovi_encoder_bits_adapter.h"
#include "vive_dovi_encoder_rational_adapter.h"
#include "vive_dovi_encoder_configure_adapter.h"
#include "vive_dovi_encoder_mapping_adapter.h"
#include "vive_dovi_encoder_color_adapter.h"
#include "vive_dovi_encoder_extensions_adapter.h"

typedef struct ViveDOVIEncoder {
    DOVIContext *s;
    const AVDOVIMetadata *metadata;
    int flags;
    uint8_t **out;
    int *size;
    PutBitContext bits;
} ViveDOVIEncoder;

static inline ViveDOVIEncoder *dve_job(uint64_t ptr)
{
    return (ViveDOVIEncoder *)(uintptr_t)ptr;
}

DVE_LEAF(input, uint64_t job, uint64_t *present, uint64_t *flags)
{
    *present = !!dve_job(job)->metadata;
    *flags = dve_job(job)->flags;
    return true;
}

DVE_LEAF(empty, uint64_t job)
{
    *dve_job(job)->out = NULL;
    *dve_job(job)->size = 0;
    return true;
}

DVE_LEAF(parts, uint64_t job, uint64_t *pb, uint64_t *hdr, uint64_t *mapping, uint64_t *color,
         uint64_t *id, uint64_t *count, uint64_t *configured, uint64_t *profile)
{
    ViveDOVIEncoder *j = dve_job(job);
    const AVDOVIDataMapping *m = av_dovi_get_mapping(j->metadata);
    av_assert0(j->s->cfg.dv_profile);
    *pb = (uintptr_t)&j->bits;
    *hdr = (uintptr_t)av_dovi_get_header(j->metadata);
    *mapping = (uintptr_t)m;
    *color = (uintptr_t)av_dovi_get_color(j->metadata);
    *id = m->vdr_rpu_id;
    *count = j->metadata->num_ext_blocks;
    *configured = j->s->cfg.dv_md_compression;
    *profile = j->s->cfg.dv_profile;
    return true;
}

DVE_LEAF(header, uint64_t hdr, uint64_t *kind, uint64_t *format, uint64_t *profile,
         uint64_t *level, uint64_t *chroma, uint64_t *coeff, uint64_t *shift,
         uint64_t *norm, uint64_t *full)
{
    const AVDOVIRpuDataHeader *h = (const void *)(uintptr_t)hdr;
    *kind = h->rpu_type;
    *format = h->rpu_format;
    *profile = h->vdr_rpu_profile;
    *level = h->vdr_rpu_level;
    *chroma = h->chroma_resampling_explicit_filter_flag;
    *coeff = h->coef_data_type;
    *shift = h->coef_log2_denom;
    *norm = h->vdr_rpu_normalized_idc;
    *full = h->bl_video_full_range_flag;
    return true;
}

DVE_LEAF(depths, uint64_t hdr, uint64_t *base, uint64_t *enhancement, uint64_t *vdr,
         uint64_t *ext_low, uint64_t *ext_high, uint64_t *spatial, uint64_t *el_spatial,
         uint64_t *residual)
{
    const AVDOVIRpuDataHeader *h = (const void *)(uintptr_t)hdr;
    *base = h->bl_bit_depth;
    *enhancement = h->el_bit_depth;
    *vdr = h->vdr_bit_depth;
    *ext_low = h->ext_mapping_idc_0_4;
    *ext_high = h->ext_mapping_idc_5_7;
    *spatial = h->spatial_resampling_filter_flag;
    *el_spatial = h->el_spatial_resampling_filter_flag;
    *residual = h->disable_residual_flag;
    return true;
}

DVE_LEAF(slot, uint64_t job, uint64_t family, uint64_t id, uint64_t *out)
{
    DOVIContext *s = dve_job(job)->s;
    if (family == 0)
        *out = (uintptr_t)s->vdr[id];
    else if (family == 1)
        *out = (uintptr_t)s->dm;
    else
        *out = (uintptr_t)s->ext_blocks;
    return true;
}

DVE_LEAF(alloc_slot, uint64_t job, uint64_t family, uint64_t id, uint64_t *out)
{
    DOVIContext *s = dve_job(job)->s;
    if (family == 0)
        *out = (uintptr_t)(s->vdr[id] = av_refstruct_allocz(sizeof(*s->vdr[id])));
    else if (family == 1)
        *out = (uintptr_t)(s->dm = av_refstruct_allocz(sizeof(*s->dm)));
    else
        *out = (uintptr_t)(s->ext_blocks = av_refstruct_allocz(sizeof(*s->ext_blocks)));
    return true;
}

DVE_LEAF(drop, uint64_t job, uint64_t family, uint64_t id)
{
    DOVIContext *s = dve_job(job)->s;
    if (family == 0)
        av_refstruct_unref(&s->vdr[id]);
    else
        av_refstruct_unref(&s->ext_blocks);
    return true;
}

DVE_LEAF(mapping_equal, uint64_t old, uint64_t mapping, uint64_t *equal)
{
    *equal = !memcmp((const void *)(uintptr_t)old, (const void *)(uintptr_t)mapping,
                     sizeof(AVDOVIDataMapping));
    return true;
}

DVE_LEAF(color_default, uint64_t color, uint64_t *equal)
{
    *equal = !memcmp((const void *)(uintptr_t)color, &ff_dovi_color_default,
                     sizeof(ff_dovi_color_default));
    return true;
}

static const AVRational *dve_matrix(uint64_t color, uint64_t group)
{
    const AVDOVIColorMetadata *c = (const void *)(uintptr_t)color;
    return group == 0 ? c->ycc_to_rgb_matrix : group == 1 ? c->ycc_to_rgb_offset : c->rgb_to_lms_matrix;
}

DVE_LEAF(same_rational, uint64_t old, uint64_t color, uint64_t group, uint64_t i, uint64_t *equal)
{
    *equal = !av_cmp_q(dve_matrix(old, group)[i], dve_matrix(color, group)[i]);
    return true;
}

DVE_LEAF(same_signal, uint64_t old, uint64_t color, uint64_t *equal)
{
    const AVDOVIColorMetadata *a = (const void *)(uintptr_t)old;
    const AVDOVIColorMetadata *b = (const void *)(uintptr_t)color;
    *equal = !memcmp(&a->signal_eotf, &b->signal_eotf,
                     sizeof(*a) - offsetof(AVDOVIColorMetadata, signal_eotf));
    return true;
}

DVE_LEAF(ext_record, uint64_t job, uint64_t i, uint64_t *block, uint64_t *level)
{
    const AVDOVIDmData *dm = av_dovi_get_ext(dve_job(job)->metadata, i);
    *block = (uintptr_t)dm;
    *level = dm->level;
    return true;
}

DVE_LEAF(static_count, uint64_t ext, uint64_t *count)
{
    const DOVIExt *e = (const void *)(uintptr_t)ext;
    *count = e->num_static;
    return true;
}

DVE_LEAF(match_static, uint64_t ext, uint64_t i, uint64_t block, uint64_t *equal)
{
    const DOVIExt *e = (const void *)(uintptr_t)ext;
    *equal = !memcmp(&e->dm_static[i], (const void *)(uintptr_t)block, sizeof(AVDOVIDmData));
    return true;
}

DVE_LEAF(swap_static, uint64_t ext, uint64_t found, uint64_t desired)
{
    DOVIExt *e = (void *)(uintptr_t)ext;
    FFSWAP(AVDOVIDmData, e->dm_static[found], e->dm_static[desired]);
    return true;
}

DVE_LEAF(invalid, uint64_t job, uint64_t field, uint64_t value)
{
    if (field == 0)
        av_log(dve_job(job)->s->logctx, AV_LOG_ERROR, "Unhandled RPU type %"PRIu8"\n", (uint8_t)value);
    else
        av_log(dve_job(job)->s->logctx, AV_LOG_ERROR, "Invalid ext block level %d\n", (int)value);
    return true;
}

DVE_LEAF(mapping_budget, uint64_t mapping, uint64_t *budget)
{
    return vive_dovi_encode_mapping_budget(mapping, budget);
}

DVE_LEAF(start, uint64_t job, uint64_t budget, uint64_t *allocated)
{
    ViveDOVIEncoder *j = dve_job(job);
    av_fast_padded_malloc(&j->s->rpu_buf, &j->s->rpu_buf_sz, budget);
    *allocated = !!j->s->rpu_buf;
    if (*allocated)
        init_put_bits(&j->bits, j->s->rpu_buf, j->s->rpu_buf_sz);
    return true;
}

DVE_LEAF(publish_header, uint64_t job, uint64_t hdr)
{
    dve_job(job)->s->header = *(const AVDOVIRpuDataHeader *)(uintptr_t)hdr;
    return true;
}

DVE_LEAF(select_mapping, uint64_t job, uint64_t old)
{
    dve_job(job)->s->mapping = (const AVDOVIDataMapping *)(uintptr_t)old;
    return true;
}

DVE_LEAF(write_mapping, uint64_t pb, uint64_t hdr, uint64_t mapping)
{
    return vive_dovi_encode_mapping(pb, hdr, mapping);
}

DVE_LEAF(store_mapping, uint64_t old, uint64_t mapping)
{
    memcpy((void *)(uintptr_t)old, (const void *)(uintptr_t)mapping, sizeof(AVDOVIDataMapping));
    return true;
}

DVE_LEAF(write_color, uint64_t pb, uint64_t color, uint64_t profile, uint64_t compressed)
{
    return vive_dovi_encode_color(pb, color, profile, compressed);
}

DVE_LEAF(store_color, uint64_t job, uint64_t color)
{
    DOVIContext *s = dve_job(job)->s;
    memcpy(s->dm, (const void *)(uintptr_t)color, sizeof(*s->dm));
    s->color = s->dm;
    return true;
}

DVE_LEAF(write_extension, uint64_t pb, uint64_t block, uint64_t version)
{
    return vive_dovi_encode_extension(pb, block, version);
}

DVE_LEAF(clear_records, uint64_t ext, uint64_t family)
{
    DOVIExt *e = (void *)(uintptr_t)ext;
    if (family)
        e->num_static = 0;
    else
        e->num_dynamic = 0;
    return true;
}

DVE_LEAF(append_record, uint64_t job, uint64_t ext, uint64_t family, uint64_t block)
{
    DOVIExt *e = (void *)(uintptr_t)ext;
    AVDOVIDmData *dst = family ? &e->dm_static[e->num_static++] : &e->dm_dynamic[e->num_dynamic++];
    memcpy(dst, (const void *)(uintptr_t)block, FFMIN(sizeof(*dst), dve_job(job)->metadata->ext_block_size));
    return true;
}

DVE_LEAF(default, uint64_t job)
{
    dve_job(job)->s->color = &ff_dovi_color_default;
    return true;
}

DVE_LEAF(finish, uint64_t job, uint64_t pb, uint64_t flags, uint64_t *status)
{
    return vive_dovi_encode_wrap(job, pb, flags, status);
}

#include "vive_dovi_encoder_wrap_adapter.h"
#undef DVE_LEAF

int ff_dovi_rpu_generate(DOVIContext *s, const AVDOVIMetadata *metadata,
                         int flags, uint8_t **out_rpu, int *out_size)
{
    ViveDOVIEncoder job = { .s = s, .metadata = metadata, .flags = flags, .out = out_rpu, .size = out_size };
    uint64_t result;
    if (!vive_dovi_encode_generate((uintptr_t)&job, &result))
        return AVERROR_INVALIDDATA;
    return result == 0 ? 0 : result == 1 ? AVERROR(EINVAL) :
           result == 3 ? AVERROR(ENOMEM) : AVERROR_INVALIDDATA;
}
#endif
