/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DOVI_EXTENSIONS_ADAPTER_H
#define VIVE_DOVI_EXTENSIONS_ADAPTER_H
#include "h26x_bit_context.h"
#include "vive_dovi.h"

typedef struct ViveDOVIExtensions {
    DOVIContext *s;
    AVDOVIDmData discard;
} ViveDOVIExtensions;

#define DV_EXT(name, ...) bool ff_vive_dvext_##name(__VA_ARGS__); bool ff_vive_dvext_##name(__VA_ARGS__)

static inline ViveDOVIExtensions *vive_dovi_extension_job(uint64_t job)
{
    return (ViveDOVIExtensions *)(uintptr_t)job;
}

static inline AVDOVIDmData *vive_dovi_dm_block(uint64_t block)
{
    return (AVDOVIDmData *)(uintptr_t)block;
}

DV_EXT(layout, uint64_t job, uint64_t *present, uint64_t *ns, uint64_t *nd,
       uint64_t *max_static, uint64_t *max_dynamic)
{
    DOVIExt *ext = vive_dovi_extension_job(job)->s->ext_blocks;
    *present = !!ext;
    *ns = ext ? ext->num_static : 0;
    *nd = ext ? ext->num_dynamic : 0;
    *max_static = FF_ARRAY_ELEMS(ext->dm_static);
    *max_dynamic = FF_ARRAY_ELEMS(ext->dm_dynamic);
    return true;
}

DV_EXT(create, uint64_t job, uint64_t *allocated)
{
    DOVIContext *s = vive_dovi_extension_job(job)->s;
    s->ext_blocks = av_refstruct_allocz(sizeof(*s->ext_blocks));
    *allocated = !!s->ext_blocks;
    return true;
}

DV_EXT(begin, uint64_t job, uint64_t kind, uint64_t index, uint64_t level, uint64_t *block)
{
    ViveDOVIExtensions *j = vive_dovi_extension_job(job);
    DOVIExt *ext = j->s->ext_blocks;
    AVDOVIDmData *dm;
    switch (kind) {
    case 0:
        ext->num_dynamic = index + 1;
        dm = &ext->dm_dynamic[index];
        break;
    case 1:
        ext->num_static = index + 1;
        dm = &ext->dm_static[index];
        break;
    default:
        dm = &j->discard;
    }
    memset(dm, 0, sizeof(*dm));
    dm->level = level;
    *block = (uintptr_t)dm;
    return true;
}

DV_EXT(compressed, uint64_t job, uint64_t level)
{
    av_log(vive_dovi_extension_job(job)->s->logctx, AV_LOG_WARNING,
           "Compressed DM RPU contains static extension block level %d\n", (int)level);
    return true;
}

DV_EXT(version, uint64_t job, uint64_t version)
{
    avpriv_request_sample(vive_dovi_extension_job(job)->s->logctx,
                          "Dolby Vision DM v%d", (int)version);
    return true;
}

DV_EXT(level, uint64_t job, uint64_t version, uint64_t level)
{
    avpriv_request_sample(vive_dovi_extension_job(job)->s->logctx,
                          "Dolby Vision DM v%d level %u", (int)version, (unsigned)level);
    return true;
}

DV_EXT(bad_weight, uint64_t job, uint64_t weight)
{
    av_log(vive_dovi_extension_job(job)->s->logctx, AV_LOG_ERROR,
           "RPU validation failed: -1 <= dm->l2.ms_weight = %d <= 4095\n", (int)weight);
    return true;
}

DV_EXT(reset, uint64_t job)
{
    ff_dovi_ctx_unref(vive_dovi_extension_job(job)->s);
    return true;
}

DV_EXT(luminance, uint64_t block, uint64_t level, uint64_t low, uint64_t high, uint64_t avg)
{
    AVDOVIDmData *dm = vive_dovi_dm_block(block);
    if (level == 1)
        dm->l1 = (AVDOVIDmLevel1){ low, high, avg };
    else
        dm->l3 = (AVDOVIDmLevel3){ low, high, avg };
    return true;
}

DV_EXT(trim, uint64_t block, uint64_t level, uint64_t target, uint64_t slope, uint64_t offset,
       uint64_t power, uint64_t chroma, uint64_t saturation, uint64_t weight)
{
    AVDOVIDmData *dm = vive_dovi_dm_block(block);
    if (level == 2) {
        dm->l2 = (AVDOVIDmLevel2){ target, slope, offset, power, chroma, saturation, (int16_t)weight };
    } else {
        dm->l8.target_display_index  = target;
        dm->l8.trim_slope           = slope;
        dm->l8.trim_offset          = offset;
        dm->l8.trim_power           = power;
        dm->l8.trim_chroma_weight   = chroma;
        dm->l8.trim_saturation_gain = saturation;
        dm->l8.ms_weight            = weight;
    }
    return true;
}

DV_EXT(anchor, uint64_t block, uint64_t pq, uint64_t power)
{
    vive_dovi_dm_block(block)->l4 = (AVDOVIDmLevel4){ pq, power };
    return true;
}

DV_EXT(offsets, uint64_t block, uint64_t left, uint64_t right, uint64_t top, uint64_t bottom)
{
    vive_dovi_dm_block(block)->l5 = (AVDOVIDmLevel5){ left, right, top, bottom };
    return true;
}

DV_EXT(hdr10, uint64_t block, uint64_t high, uint64_t low, uint64_t cll, uint64_t fall)
{
    vive_dovi_dm_block(block)->l6 = (AVDOVIDmLevel6){ high, low, cll, fall };
    return true;
}

DV_EXT(mode, uint64_t block, uint64_t level, uint64_t mode, uint64_t version)
{
    AVDOVIDmData *dm = vive_dovi_dm_block(block);
    if (level == 255) {
        dm->l255.dm_run_mode = mode;
        dm->l255.dm_run_version = version;
    } else {
        dm->l254.dm_mode = mode;
        dm->l254.dm_version_index = version;
    }
    return true;
}

DV_EXT(vector, uint64_t block, uint64_t field, uint64_t index, uint64_t value)
{
    AVDOVIDmData *dm = vive_dovi_dm_block(block);
    uint8_t *dst = field == 0 ? dm->l8.saturation_vector_field :
                   field == 1 ? dm->l8.hue_vector_field : dm->l255.dm_debug;
    dst[index] = value;
    return true;
}

DV_EXT(contrast, uint64_t block, uint64_t value)
{
    vive_dovi_dm_block(block)->l8.target_mid_contrast = value;
    return true;
}

DV_EXT(clip, uint64_t block, uint64_t value)
{
    vive_dovi_dm_block(block)->l8.clip_trim = value;
    return true;
}

DV_EXT(source, uint64_t block, uint64_t index)
{
    vive_dovi_dm_block(block)->l9.source_primary_index = index;
    return true;
}

DV_EXT(target, uint64_t block, uint64_t index, uint64_t high, uint64_t low, uint64_t primary)
{
    AVDOVIDmLevel10 *dm = &vive_dovi_dm_block(block)->l10;
    dm->target_display_index = index;
    dm->target_max_pq = high;
    dm->target_min_pq = low;
    dm->target_primary_index = primary;
    return true;
}

DV_EXT(xy, uint64_t block, uint64_t level, uint64_t which, uint64_t x, uint64_t y, uint64_t denom)
{
    AVDOVIDmData *dm = vive_dovi_dm_block(block);
    AVColorPrimariesDesc *p = level == 9 ? &dm->l9.source_display_primaries :
                                           &dm->l10.target_display_primaries;
    AVCIExy *point[] = { &p->prim.r, &p->prim.g, &p->prim.b, &p->wp };
    *point[which] = (AVCIExy){ av_make_q((int)x, denom), av_make_q((int)y, denom) };
    return true;
}

DV_EXT(content, uint64_t block, uint64_t kind, uint64_t white, uint64_t reference)
{
    AVDOVIDmLevel11 *dm = &vive_dovi_dm_block(block)->l11;
    dm->content_type = kind;
    dm->whitepoint = white;
    dm->reference_mode_flag = reference;
    return true;
}

#undef DV_EXT

static int parse_ext_blocks(DOVIContext *s, GetBitContext *gb, int ver,
                            int compression, int err_recognition)
{
    ViveDOVIExtensions job = { .s = s };
    FFViveH26xBits bits = ff_vive_h26x_bits(gb);
    uint64_t status, next;
    if (!vive_dovi_extensions(bits.data, bits.bytes, bits.pos, bits.limit, (uintptr_t)&job,
                              ver, compression, err_recognition & (AV_EF_AGGRESSIVE | AV_EF_EXPLODE),
                              &status, &next))
        return AVERROR_INVALIDDATA;
    ff_vive_h26x_at(gb, next);
    return status == 2 ? AVERROR(ENOMEM) : status == 1 ? AVERROR_INVALIDDATA : 0;
}
#endif
