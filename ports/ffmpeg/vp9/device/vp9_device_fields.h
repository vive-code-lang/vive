/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_DEVICE_FIELDS_H
#define VIVE_VP9_DEVICE_FIELDS_H
#include "vp9_device.h"
#include "libavcodec/vp9shared.h"
#include "libavutil/avassert.h"
#include "libavutil/pixdesc.h"

#define VP9_PICTURE_FIELDS(X) \
    X(profile, profile, 0) X(depth, bpp, 0) X(keyframe, keyframe, 0) X(error_resilient, errorres, 0) \
    X(intra_only, intraonly, 0) X(reset_context, resetctx, 0) X(refresh_context, refreshctx, 0) \
    X(parallel, parallelmode, 0) X(context, framectxid, 0) X(filter_level, filter.level, 0) \
    X(sharpness, filter.sharpness, 1) X(filter_delta, lf_delta.enabled, 0) \
    X(q_ac, yac_qi, 0) X(q_dc, ydc_qdelta, 1) X(uv_dc, uvdc_qdelta, 1) X(uv_ac, uvac_qdelta, 1) \
    X(lossless, lossless, 0) X(segmentation, segmentation.enabled, 0) X(temporal, segmentation.temporal, 0) \
    X(absolute, segmentation.absolute_vals, 0) X(update_map, segmentation.update_map, 0) \
    X(tile_cols_log2, tiling.log2_tile_cols, 0) X(tile_rows_log2, tiling.log2_tile_rows, 0) \
    X(header_bytes, uncompressed_header_size, 1) X(partition_bytes, compressed_header_size, 1)

#define VP9_NAMED(name, native, sign) int32_t name;
typedef struct VP9PictureFields { VP9_PICTURE_FIELDS(VP9_NAMED) } VP9PictureFields;
#undef VP9_NAMED

typedef struct VP9DevicePicture {
    VP9PictureFields f;
    uint64_t macro_cols, macro_rows, inter, show, high_precision, filter, color, luma_extra, chroma_extra;
    uint32_t references[8], selected[3];
    uint8_t active[3], signs[4], tree[7], prediction[3];
    int8_t reference_delta[4], mode_delta[2];
} VP9DevicePicture;

typedef uint32_t (*VP9SurfaceID)(const AVFrame *frame);

static inline void vp9_device_picture(VP9DevicePicture *p, const VP9SharedContext *s,
                                      const AVPixFmtDescriptor *fmt, int width, int height, int colorspace,
                                      VP9SurfaceID surface, int include_predictions)
{
#define VP9_OFFSET(name, native, sign) { offsetof(VP9BitstreamHeader, native), sizeof(s->h.native) + (sign << 8) },
    static const uint16_t layout[][2] = { VP9_PICTURE_FIELDS(VP9_OFFSET) };
#undef VP9_OFFSET
    av_assert0(vive_vp9_device_picture((const uint8_t *)&s->h, sizeof(s->h), (const uint8_t *)layout, sizeof(layout),
               (uint8_t *)&p->f, sizeof(p->f), HAVE_BIGENDIAN, width, height, s->h.keyframe, s->h.invisible,
               s->h.highprecisionmvs, s->h.filtermode, colorspace, fmt->comp[0].depth, fmt->comp[1].depth,
               &p->macro_cols, &p->macro_rows, &p->inter, &p->show, &p->high_precision, &p->filter,
               &p->color, &p->luma_extra, &p->chroma_extra));
    for (unsigned i = 0; i < 8; i++) p->references[i] = surface(s->refs[i].f);
    av_assert0(vive_vp9_device_references(s->h.refidx, sizeof(s->h.refidx), s->h.signbias, sizeof(s->h.signbias),
               (const uint8_t *)p->references, sizeof(p->references), p->active, sizeof(p->active),
               p->signs, sizeof(p->signs), (uint8_t *)p->selected, sizeof(p->selected), HAVE_BIGENDIAN));
    av_assert0(vive_vp9_device_probabilities(s->h.segmentation.prob, sizeof(s->h.segmentation.prob),
               s->h.segmentation.pred_prob, sizeof(s->h.segmentation.pred_prob), (uint8_t *)s->h.lf_delta.ref,
               sizeof(s->h.lf_delta.ref), (uint8_t *)s->h.lf_delta.mode, sizeof(s->h.lf_delta.mode),
               p->tree, sizeof(p->tree), p->prediction, sizeof(p->prediction),
               (uint8_t *)p->reference_delta, sizeof(p->reference_delta), (uint8_t *)p->mode_delta, sizeof(p->mode_delta),
               include_predictions));
}
#define VP9_DEVICE_ARRAY(dst, src, sign) \
    av_assert0(vive_vp9_device_array((const uint8_t *)(src), sizeof(src), (uint8_t *)(dst), sizeof(dst), \
                                    sizeof((dst)[0]), sign, HAVE_BIGENDIAN))
#undef VP9_PICTURE_FIELDS

static inline void vp9_device_segments(const VP9BitstreamHeader *h, void *enabled, size_t enlen,
                                       void *values, size_t vlen, void *quant, size_t qlen, void *levels, size_t llen)
{
#define SEG(member) (offsetof(VP9BitstreamHeader, segmentation.feat[0].member) - offsetof(VP9BitstreamHeader, segmentation.feat))
    static const uint16_t layout[] = { SEG(q_enabled), SEG(lf_enabled), SEG(ref_enabled), SEG(skip_enabled),
                                      SEG(q_val), SEG(lf_val), SEG(ref_val), SEG(qmul), SEG(lflvl) };
#undef SEG
    av_assert0(vive_vp9_device_segments((const uint8_t *)h->segmentation.feat, sizeof(h->segmentation.feat),
               (const uint8_t *)layout, sizeof(layout), enabled, enlen, values, vlen, quant, qlen, levels, llen,
               sizeof(h->segmentation.feat[0]), HAVE_BIGENDIAN));
}
#endif
