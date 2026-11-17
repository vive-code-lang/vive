/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Adapted from FFmpeg HEVC ps.c, 2012–2013 Guillaume Martres, Mickael
 * Raulet, Gildas Cocherel and 2013 Vittorio Giovara.
 */
#include <vive_hevc_scaling.h>

#include <bit_context.h>

static void set_default_scaling_list_data(ScalingList *sl)
{
    vive_hevc_scaling_defaults((uint8_t *)&sl->sl, sizeof(sl->sl),
                               (uint8_t *)&sl->sl_dc, sizeof(sl->sl_dc));
}

static int scaling_list_data(GetBitContext *gb, AVCodecContext *avctx,
                             ScalingList *sl, const HEVCSPS *sps)
{
    FFViveH26xBits reader = ff_vive_h26x_bits(gb);
    uint64_t next, error, detail;
    if (!vive_hevc_scaling_data(reader.data, reader.bytes, reader.pos, reader.limit,
                                (uint8_t *)&sl->sl, sizeof(sl->sl),
                                (uint8_t *)&sl->sl_dc, sizeof(sl->sl_dc),
                                sps->chroma_format_idc, &next, &error, &detail))
        return AVERROR_INVALIDDATA;
    ff_vive_h26x_at(gb, next);
    if (error == 1)
        av_log(avctx, AV_LOG_ERROR, "Invalid delta in scaling list data: %d.\n", (int)(uint32_t)detail);
    return error ? AVERROR_INVALIDDATA : 0;
}

static int map_pixel_format(AVCodecContext *avctx, HEVCSPS *sps)
{
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_GRAY8,  AV_PIX_FMT_YUV420P,   AV_PIX_FMT_YUV422P,   AV_PIX_FMT_YUV444P,
        AV_PIX_FMT_GRAY9,  AV_PIX_FMT_YUV420P9,  AV_PIX_FMT_YUV422P9,  AV_PIX_FMT_YUV444P9,
        AV_PIX_FMT_GRAY10, AV_PIX_FMT_YUV420P10, AV_PIX_FMT_YUV422P10, AV_PIX_FMT_YUV444P10,
        AV_PIX_FMT_GRAY12, AV_PIX_FMT_YUV420P12, AV_PIX_FMT_YUV422P12, AV_PIX_FMT_YUV444P12
    };
    const AVPixFmtDescriptor *desc;
    uint64_t format, shift;
    if (!vive_hevc_scaling_format(sps->bit_depth, sps->chroma_format_idc, &format, &shift)) {
        av_log(avctx, AV_LOG_ERROR,
               "The following bit-depths are currently specified: 8, 9, 10 and 12 bits, "
               "chroma_format_idc is %d, depth is %d\n", sps->chroma_format_idc, sps->bit_depth);
        return AVERROR_INVALIDDATA;
    }
    if (format < FF_ARRAY_ELEMS(formats))
        sps->pix_fmt = formats[format];
    desc = av_pix_fmt_desc_get(sps->pix_fmt);
    if (!desc)
        return AVERROR(EINVAL);
    sps->hshift[0] = sps->vshift[0] = 0;
    sps->hshift[1] = sps->hshift[2] = desc->log2_chroma_w;
    sps->vshift[1] = sps->vshift[2] = desc->log2_chroma_h;
    sps->pixel_shift = shift;
    return 0;
}
