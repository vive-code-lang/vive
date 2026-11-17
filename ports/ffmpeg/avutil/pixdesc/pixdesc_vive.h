/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_pixdesc.h>
#include <pix_catalog.h>
#include "libavutil/avassert.h"

#define PD_ROWS (const uint8_t *)pd_rows, sizeof(pd_rows)
#define PD_NAMES (const uint8_t *)pd_text, sizeof(pd_text)
#define PD_STRING(s) (const uint8_t *)(s), strlen(s)

static const AVPixFmtDescriptor *pd_descriptor(uint64_t index, int next)
{
    uint64_t id;
    av_assert0(vive_pd_ordinal(PD_ROWS, index, next, &id));
    return id == UINT64_MAX ? NULL : &pd_descriptors[id];
}

const AVPixFmtDescriptor *av_pix_fmt_desc_get(enum AVPixelFormat fmt)
{
    return pd_descriptor(fmt, 0);
}

enum AVPixelFormat av_pix_fmt_desc_get_id(const AVPixFmtDescriptor *desc)
{
    uintptr_t delta = (uintptr_t)desc - (uintptr_t)pd_descriptors;
    return delta < sizeof(pd_descriptors) ? (enum AVPixelFormat)(delta / sizeof(*desc)) : AV_PIX_FMT_NONE;
}

const AVPixFmtDescriptor *av_pix_fmt_desc_next(const AVPixFmtDescriptor *prev)
{
    return pd_descriptor(prev ? (uint64_t)av_pix_fmt_desc_get_id(prev) : UINT64_MAX, 1);
}

const char *av_get_pix_fmt_name(enum AVPixelFormat fmt)
{
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(fmt);
    return desc ? desc->name : NULL;
}

enum AVPixelFormat av_get_pix_fmt(const char *name)
{
    uint64_t id;
    uint8_t scratch[31];
    av_assert0(vive_pd_find(PD_ROWS, PD_NAMES, PD_STRING(name), scratch, sizeof(scratch), HAVE_BIGENDIAN,
                            AV_PIX_FMT_RGB32, AV_PIX_FMT_BGR32, &id));
    return (enum AVPixelFormat)id;
}

enum AVPixelFormat av_pix_fmt_swap_endianness(enum AVPixelFormat fmt)
{
    const char *name = av_get_pix_fmt_name(fmt);
    uint64_t id;
    if (!name) return AV_PIX_FMT_NONE;
    uint8_t scratch[15];
    av_assert0(vive_pd_swap(PD_ROWS, PD_NAMES, PD_STRING(name), scratch, sizeof(scratch), &id));
    return (enum AVPixelFormat)id;
}

int av_pix_fmt_get_chroma_sub_sample(enum AVPixelFormat fmt, int *h, int *v)
{
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(fmt);
    if (!desc) return AVERROR(ENOSYS);
    *h = desc->log2_chroma_w;
    *v = desc->log2_chroma_h;
    return 0;
}

static void pd_geometry_of(const AVPixFmtDescriptor *desc, uint64_t *bits, uint64_t *pad)
{
    uint64_t planes;
    av_assert0(vive_pd_geometry((const uint8_t *)desc->comp, sizeof(desc->comp),
                                0, sizeof(int), HAVE_BIGENDIAN, desc->nb_components,
                                desc->log2_chroma_w + desc->log2_chroma_h, desc->flags,
                                bits, pad, &planes));
}

int av_get_bits_per_pixel(const AVPixFmtDescriptor *desc)
{
    uint64_t bits, padded;
    pd_geometry_of(desc, &bits, &padded);
    return (int)bits;
}

int av_get_padded_bits_per_pixel(const AVPixFmtDescriptor *desc)
{
    uint64_t bits, padded;
    pd_geometry_of(desc, &bits, &padded);
    return (int)padded;
}

int av_pix_fmt_count_planes(enum AVPixelFormat fmt)
{
    uint64_t bits, padded, planes;
    return vive_pd_known_geometry(PD_ROWS, fmt, &bits, &padded, &planes) ? (int)planes : AVERROR(EINVAL);
}

char *av_get_pix_fmt_string(char *buf, int size, enum AVPixelFormat fmt)
{
    const AVPixFmtDescriptor *d = fmt < 0 ? NULL : av_pix_fmt_desc_get(fmt);
    const char *name = d ? d->name : "";
    uint64_t components = d ? d->nb_components : 0;
    uint64_t bits = d ? av_get_bits_per_pixel(d) : 0;
    if (size < 0) {
        char text[PD_LONGEST_NAME + 32];
        av_assert0(vive_pd_display(PD_STRING(name), (uint8_t *)text, sizeof(text), !d, components, bits));
        snprintf(buf, (size_t)size, "%s", text);
    } else {
        av_assert0(vive_pd_display(PD_STRING(name), (uint8_t *)buf, size, !d, components, bits));
    }
    return buf;
}

/* libavutil/tests/pixdesc.c includes this translation unit to print the color
 * classification that format negotiation uses. */
static av_unused int get_color_type(const AVPixFmtDescriptor *desc)
{
    uint64_t kind;
    av_assert0(vive_pd_family(PD_ROWS, PD_NAMES, (desc - pd_descriptors) * sizeof(pd_rows[0]), &kind));
    return (int)kind;
}

int av_get_pix_fmt_loss(enum AVPixelFormat dst, enum AVPixelFormat src, int alpha)
{
    uint64_t loss;
    av_assert0(vive_pd_loss(PD_ROWS, PD_NAMES, dst, src, alpha, &loss));
    return (int)loss;
}

enum AVPixelFormat av_find_best_pix_fmt_of_2(enum AVPixelFormat first, enum AVPixelFormat second,
                                             enum AVPixelFormat src, int alpha, int *loss)
{
    uint64_t id;
    av_assert0(vive_pd_best(PD_ROWS, PD_NAMES, first, second, src, alpha,
                            loss ? (unsigned)*loss : 0, &id));
    if (loss) *loss = av_get_pix_fmt_loss(id, src, alpha);
    return (enum AVPixelFormat)id;
}

#define PD_ENUM_API(prefix, type, result_type) \
const char *av_##prefix##_name(enum type value) \
{ \
    uint64_t off; \
    av_assert0(vive_pd_enum_name(pd_##prefix, sizeof(pd_##prefix), value, &off)); \
    return off ? pd_text + off : NULL; \
} \
result_type av_##prefix##_from_name(const char *name) \
{ \
    uint64_t id; \
    av_assert0(vive_pd_enum_find(pd_##prefix, sizeof(pd_##prefix), PD_NAMES, PD_STRING(name), &id)); \
    return (int)id; \
}

PD_ENUM_API(color_range, AVColorRange, int)
PD_ENUM_API(color_primaries, AVColorPrimaries, int)
PD_ENUM_API(color_transfer, AVColorTransferCharacteristic, int)
PD_ENUM_API(color_space, AVColorSpace, int)
PD_ENUM_API(chroma_location, AVChromaLocation, int)
PD_ENUM_API(alpha_mode, AVAlphaMode, enum AVAlphaMode)

int av_chroma_location_enum_to_pos(int *x, int *y, enum AVChromaLocation pos)
{
    uint64_t xx, yy;
    if (!vive_pd_chroma_pos(pos, &xx, &yy)) return AVERROR(EINVAL);
    *x = xx;
    *y = yy;
    return 0;
}

enum AVChromaLocation av_chroma_location_pos_to_enum(int x, int y)
{
    uint64_t pos;
    av_assert0(vive_pd_chroma_id(x, y, &pos));
    return (enum AVChromaLocation)pos;
}

#undef PD_ENUM_API
#undef PD_STRING
#undef PD_NAMES
#undef PD_ROWS
