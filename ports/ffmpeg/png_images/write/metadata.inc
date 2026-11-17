/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include <vive_png_writer.h>
#include <value-results/vive_png_writer_start.h>
#include <value-results/vive_png_writer_end_image.h>
#include <value-results/vive_png_writer_header.h>
#include <value-results/vive_png_writer_payload.h>
#include <value-results/vive_png_writer_icc_name.h>
#include <value-results/vive_png_writer_colors.h>
#include <value-results/vive_png_writer_light.h>
#include <value-results/vive_png_writer_primaries.h>
#include <value-results/vive_png_writer_mastering.h>
#include <value-results/vive_png_writer_gamma.h>
#include <value-results/vive_png_writer_significant.h>
#include <value-results/vive_png_writer_palette.h>
#include <value-results/vive_png_writer_initialize.h>
#include <value-results/vive_png_writer_packet_size.h>
#include <value-results/vive_png_writer_metadata_size.h>
#include <value-results/vive_png_writer_palette_sequence.h>
#include <value-results/vive_png_writer_candidate.h>
#include <value-results/vive_png_writer_animation_step.h>
#include <value-results/vive_png_writer_trial_result.h>
#include <value-results/vive_png_writer_retain.h>
#include <value-results/vive_png_writer_chunk.h>

#define PNG_OUT(s) (s)->bytestream, (size_t)((s)->bytestream_end - (s)->bytestream)
#define PNG_APPEND(s, name, ...) do {                                         \
    struct name ## _result bytes = name(__VA_ARGS__);                         \
    if (!bytes.ok) return AVERROR_INVALIDDATA;                                \
    (s)->bytestream += bytes.out_written;                                     \
} while (0)

static int png_checked_headers(AVCodecContext *avctx, const AVFrame *pict)
{
    PNGEncContext *s = avctx->priv_data;
    const AVFrameSideData *stereo = av_frame_get_side_data(pict, AV_FRAME_DATA_STEREO3D);
    int stereo_value = 2;
    if (stereo) {
        const AVStereo3D *side = (const AVStereo3D *)stereo->data;
        if (side->type == AV_STEREO3D_SIDEBYSIDE)
            stereo_value = !(side->flags & AV_STEREO3D_FLAG_INVERT);
        else if (side->type != AV_STEREO3D_2D)
            av_log(avctx, AV_LOG_WARNING, "Only side-by-side stereo3d flag can be defined within sTER chunk\n");
    }
    PNG_APPEND(s, vive_png_writer_header, PNG_OUT(s), avctx->width, avctx->height, s->bit_depth, s->color_type,
               s->is_progressive, s->dpm, avctx->sample_aspect_ratio.num, avctx->sample_aspect_ratio.den, stereo_value);
    AVBufferRef *exif = NULL;
    int ret = ff_exif_get_buffer(avctx, pict, &exif, AV_EXIF_TIFF_HEADER);
    if (exif) {
        if (exif->size <= INT_MAX - AV_INPUT_BUFFER_PADDING_SIZE) {
            struct vive_png_writer_payload_result bytes = vive_png_writer_payload(exif->data, exif->size,
                                                                                  PNG_OUT(s), MKBETAG('e','X','I','f'));
            av_buffer_unref(&exif);
            if (!bytes.ok)
                return AVERROR_INVALIDDATA;
            s->bytestream += bytes.out_written;
        } else {
            av_log(avctx, AV_LOG_ERROR, "extremely large EXIF buffer detected, not writing\n");
            av_buffer_unref(&exif);
        }
    } else if (ret < 0) {
        av_log(avctx, AV_LOG_WARNING, "unable to attach EXIF metadata: %s\n", av_err2str(ret));
    }
    const AVFrameSideData *icc = av_frame_get_side_data(pict, AV_FRAME_DATA_ICC_PROFILE);
    if (icc && icc->size) {
        const AVDictionaryEntry *entry = av_dict_get(icc->metadata, "name", NULL, 0);
        const char *name = entry && entry->value[0] ? entry->value : "icc";
        struct vive_png_writer_icc_name_result prefix =
            vive_png_writer_icc_name((const uint8_t *)name, strlen(name), PNG_OUT(s));
        if (!prefix.ok)
            return AVERROR_INVALIDDATA;
        z_stream *z = &s->zstream.zstream;
        z->next_in = icc->data;
        z->avail_in = icc->size;
        z->next_out = s->bytestream + prefix.out_compressed_start;
        z->avail_out = s->bytestream_end - z->next_out;
        ret = deflate(z, Z_FINISH);
        deflateReset(z);
        if (ret != Z_STREAM_END)
            return AVERROR_EXTERNAL;
        PNG_APPEND(s, vive_png_writer_chunk, PNG_OUT(s), MKBETAG('i','C','C','P'), z->next_out - s->bytestream - 8);
    }
    PNG_APPEND(s, vive_png_writer_colors, PNG_OUT(s), pict->color_primaries, pict->color_trc,
               pict->color_range == AVCOL_RANGE_MPEG, icc != NULL);
    const AVFrameSideData *light = av_frame_get_side_data(pict, AV_FRAME_DATA_CONTENT_LIGHT_LEVEL);
    if (light) {
        const AVContentLightMetadata *m = (const AVContentLightMetadata *)light->data;
        PNG_APPEND(s, vive_png_writer_light, PNG_OUT(s), m->MaxCLL, m->MaxFALL);
    }
    const AVFrameSideData *master = av_frame_get_side_data(pict, AV_FRAME_DATA_MASTERING_DISPLAY_METADATA);
    if (master) {
        const AVMasteringDisplayMetadata *m = (const AVMasteringDisplayMetadata *)master->data;
        if (m->has_luminance && m->has_primaries) {
            const AVRational fields[] = {m->display_primaries[0][0], m->display_primaries[0][1],
                    m->display_primaries[1][0], m->display_primaries[1][1], m->display_primaries[2][0],
                    m->display_primaries[2][1], m->white_point[0], m->white_point[1], m->max_luminance, m->min_luminance};
            PNG_APPEND(s, vive_png_writer_mastering, (const uint8_t *)fields, sizeof(fields), PNG_OUT(s), !HAVE_BIGENDIAN, s->dpm, s->color_type);
        }
    }
    const AVColorPrimariesDesc *p = av_csp_primaries_desc_from_id(pict->color_primaries);
    if (p) {
        const AVRational fields[] = { p->wp.x, p->wp.y, p->prim.r.x, p->prim.r.y,
                                      p->prim.g.x, p->prim.g.y, p->prim.b.x, p->prim.b.y };
        PNG_APPEND(s, vive_png_writer_primaries, (const uint8_t *)fields, sizeof(fields), PNG_OUT(s), !HAVE_BIGENDIAN);
    }
    PNG_APPEND(s, vive_png_writer_gamma, PNG_OUT(s), av_double2int(av_csp_approximate_eotf_gamma(pict->color_trc)));
    PNG_APPEND(s, vive_png_writer_significant, PNG_OUT(s), (int64_t)avctx->bits_per_raw_sample, s->bit_depth, s->color_type);
    if (s->color_type == PNG_COLOR_TYPE_PALETTE)
        PNG_APPEND(s, vive_png_writer_palette, pict->data[1], AVPALETTE_SIZE, PNG_OUT(s), !HAVE_BIGENDIAN);
    return 0;
}

static int png_writer_init(AVCodecContext *avctx)
{
    PNGEncContext *s = avctx->priv_data;
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(avctx->pix_fmt);
    struct vive_png_writer_initialize_result plan = vive_png_writer_initialize(d->comp[0].depth,
            !!(d->flags & AV_PIX_FMT_FLAG_PAL), !!(d->flags & AV_PIX_FMT_FLAG_RGB),
            !!(d->flags & AV_PIX_FMT_FLAG_ALPHA), s->dpi, s->dpm, s->filter_type,
            (int64_t)avctx->compression_level, avctx->bits_per_coded_sample);
    if (!plan.ok) {
        av_log(avctx, AV_LOG_ERROR, "Only one of 'dpi' or 'dpm' options should be set\n");
        return AVERROR(EINVAL);
    }
    s->bit_depth = d->comp[0].depth;
    s->color_type = plan.out_color;
    s->bits_per_pixel = plan.out_bits;
    s->filter_type = plan.out_filter;
    s->dpm = plan.out_density;
    avctx->bits_per_coded_sample = plan.out_code;
    s->is_progressive = !!(avctx->flags & AV_CODEC_FLAG_INTERLACED_DCT);
#if !CONFIG_LIBVIVE_PNG_ENCODER
    ff_llvidencdsp_init(&s->llvidencdsp);
#endif
    return ff_deflate_init(&s->zstream, (int)plan.out_level, avctx);
}

static int png_writer_bound(AVCodecContext *avctx, int animated, uint64_t *size)
{
    PNGEncContext *s = avctx->priv_data;
    size_t row = ((size_t)avctx->width*s->bits_per_pixel + 7) >> 3;
    struct vive_png_writer_packet_size_result bound = vive_png_writer_packet_size(deflateBound(&s->zstream.zstream, row),
                                                       avctx->height, FF_INPUT_BUFFER_MIN_SIZE, animated);
    if (!bound.ok)
        return AVERROR_INVALIDDATA;
    *size = bound.out_size;
    return 0;
}

static int png_writer_extras(AVCodecContext *avctx, const AVFrame *pict, uint64_t *size)
{
    PNGEncContext *s = avctx->priv_data;
    const AVFrameSideData *icc = av_frame_get_side_data(pict, AV_FRAME_DATA_ICC_PROFILE);
    const AVFrameSideData *exif = av_frame_get_side_data(pict, AV_FRAME_DATA_EXIF);
    const AVFrameSideData *matrix = av_frame_get_side_data(pict, AV_FRAME_DATA_DISPLAYMATRIX);
    uLong bound = 0;
    if (icc && icc->size) {
        if (icc->size != (uLong)icc->size)
            return AVERROR_INVALIDDATA;
        bound = deflateBound(&s->zstream.zstream, icc->size);
    }
    struct vive_png_writer_metadata_size_result result = vive_png_writer_metadata_size(*size, bound,
                                                                                       exif ? exif->size : 0, !!matrix);
    if (!result.ok)
        return AVERROR_INVALIDDATA;
    *size = result.out_total;
    return 0;
}

static int png_writer_reset(AVFrame *p, const APNGFctlChunk *f, int bpp)
{
    size_t pitch = p->linesize[0];
    size_t span = pitch*(p->height-1) + (size_t)p->width*bpp;
    return vive_png_writer_clear(p->data[0], span, 0, pitch, f->x_offset, f->y_offset, f->width,
                                 f->height, bpp) ? 0 : AVERROR_INVALIDDATA;
}
