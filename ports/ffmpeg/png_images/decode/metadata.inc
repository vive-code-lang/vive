/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <value-results/vive_png_registered_signature.h>
#include <value-results/vive_png_registered_previous_mode.h>
#include <value-results/vive_png_registered_damage.h>
#include <value-results/vive_png_registered_wire.h>
#include <value-results/vive_png_registered_end_packet.h>
#include <value-results/vive_png_registered_header.h>
#include <value-results/vive_png_registered_density.h>
#include <value-results/vive_png_registered_significant.h>
#include <value-results/vive_png_registered_image_layout.h>
#include <value-results/vive_png_registered_text_header.h>
#include <value-results/vive_png_registered_latin_size.h>
#include <value-results/vive_png_registered_exif_hex_header.h>
#include <value-results/vive_png_registered_icc_header.h>

static int decode_zbuf(AVBPrint *bp, const uint8_t *data, const uint8_t *end, void *logctx);

static int png_header(AVCodecContext *avctx, PNGDecContext *s, const GetByteContext *gb)
{
    struct vive_png_registered_header_result h = vive_png_registered_header(gb->buffer, bytestream2_get_bytes_left(gb),
                                                 !!(s->hdr_state & PNG_IHDR), !!(s->pic_state & PNG_IDAT));
    if (!h.ok)
        return AVERROR_INVALIDDATA;
    if (av_image_check_size(h.out_w, h.out_h, 0, avctx) || h.out_error) {
        s->cur_w = s->cur_h = s->width = s->height = 0;
        if (h.out_error)
            s->bit_depth = 8;
        return AVERROR_INVALIDDATA;
    }
    s->width = s->cur_w = h.out_w;
    s->height = s->cur_h = h.out_h;
    s->bit_depth = h.out_depth;
    s->color_type = h.out_color;
    s->compression_type = 0;
    s->filter_type = h.out_filter;
    s->interlace_type = h.out_interlace;
    s->hdr_state |= PNG_IHDR;
    return 0;
}

static int png_density(AVCodecContext *avctx, PNGDecContext *s, const GetByteContext *gb)
{
    struct vive_png_registered_density_result d = vive_png_registered_density(gb->buffer,
                                              bytestream2_get_bytes_left(gb), !!(s->pic_state & PNG_IDAT));
    if (!d.ok)
        return AVERROR_INVALIDDATA;
    avctx->sample_aspect_ratio = (AVRational){d.out_num, d.out_den};
    return 0;
}

static int png_significant(PNGDecContext *s, const GetByteContext *gb)
{
    struct vive_png_registered_significant_result bits = vive_png_registered_significant(gb->buffer,
            bytestream2_get_bytes_left(gb), s->bit_depth, s->color_type, !!(s->hdr_state & PNG_IHDR),
            !!(s->pic_state & PNG_IDAT));
    if (!bits.ok)
        return AVERROR_INVALIDDATA;
    if (bits.out_bits)
        s->significant_bits = bits.out_bits;
    return 0;
}

static int png_select_format(AVCodecContext *avctx, PNGDecContext *s)
{
    static const enum AVPixelFormat formats[] = { AV_PIX_FMT_MONOBLACK, AV_PIX_FMT_GRAY8, AV_PIX_FMT_GRAY16BE,
        AV_PIX_FMT_PAL8, AV_PIX_FMT_RGB24, AV_PIX_FMT_RGB48BE, AV_PIX_FMT_RGBA, AV_PIX_FMT_RGBA64BE,
        AV_PIX_FMT_YA8, AV_PIX_FMT_YA16BE };
    struct vive_png_registered_image_layout_result v = vive_png_registered_image_layout(s->bit_depth, s->color_type,
                                       s->has_trns, avctx->codec_id == AV_CODEC_ID_APNG, s->cur_w);
    if (!v.ok)
        return AVERROR_INVALIDDATA;
    s->channels = v.out_channels;
    s->bits_per_pixel = v.out_bits;
    s->bpp = v.out_step;
    s->row_size = v.out_row;
    if (v.out_status == 1) {
        avpriv_report_missing_feature(avctx, "Bit depth %d color type %d", s->bit_depth, s->color_type);
        return AVERROR_PATCHWELCOME;
    }
    if (v.out_status)
        return AVERROR_INVALIDDATA;
    avctx->pix_fmt = formats[v.out_format];
    return 0;
}

static char *png_latin(const uint8_t *src, size_t length)
{
    struct vive_png_registered_latin_size_result size = vive_png_registered_latin_size(src, length);
    if (!size.ok)
        return NULL;
    char *out = av_malloc(size.out_size);
    if (out && !vive_png_registered_latin_text(src, length, (uint8_t *)out, size.out_size, CHAR_MIN < 0))
        av_freep(&out);
    return out;
}

static int png_exif_hex(PNGDecContext *s, const char *text)
{
    size_t length = strlen(text);
    const uint8_t *data = (const uint8_t *)text;
    struct vive_png_registered_exif_hex_header_result plan = vive_png_registered_exif_hex_header(data, length);
    if (!plan.ok)
        return AVERROR_INVALIDDATA;
    av_buffer_unref(&s->exif_data);
    s->exif_data = av_buffer_alloc(plan.out_size);
    if (!s->exif_data)
        return AVERROR(ENOMEM);
    return vive_png_registered_exif_hex(data, length, s->exif_data->data, s->exif_data->size, plan.out_begin)
           ? 0 : AVERROR_INVALIDDATA;
}

static int png_text(PNGDecContext *s, GetByteContext *gb, int compressed)
{
    const uint8_t *packet = gb->buffer;
    size_t size = bytestream2_get_bytes_left(gb);
    struct vive_png_registered_text_header_result header = vive_png_registered_text_header(packet, size, compressed);
    if (!header.ok)
        return AVERROR_INVALIDDATA;
    const uint8_t *text = packet + header.out_payload;
    size_t len = size - header.out_payload;
    AVBPrint bp;
    if (compressed) {
        int ret = decode_zbuf(&bp, text, gb->buffer_end, s->avctx);
        if (ret < 0)
            return ret;
        text = (const uint8_t *)bp.str;
        len = bp.len;
    }
    char *value = png_latin(text, len);
    if (compressed)
        av_bprint_finalize(&bp, NULL);
    if (!value)
        return AVERROR(ENOMEM);
    char *key = png_latin(packet, header.out_keyword);
    if (!key) {
        av_free(value);
        return AVERROR(ENOMEM);
    }
    if (header.out_exif) {
        if (png_exif_hex(s, value) >= 0) {
            av_free(key);
            av_free(value);
            return 0;
        }
        av_buffer_unref(&s->exif_data);
    }
    av_dict_set(&s->frame_metadata, key, value, AV_DICT_DONT_STRDUP_KEY | AV_DICT_DONT_STRDUP_VAL);
    return 0;
}

static int png_icc(PNGDecContext *s, GetByteContext *gb)
{
    struct vive_png_registered_icc_header_result profile = vive_png_registered_icc_header(gb->buffer,
            bytestream2_get_bytes_left(gb), (uint8_t *)s->iccp_name, sizeof(s->iccp_name));
    if (!profile.ok) {
        s->iccp_name[0] = 0;
        return AVERROR_INVALIDDATA;
    }
    AVBPrint bp;
    int ret = decode_zbuf(&bp, gb->buffer + profile.out_payload, gb->buffer_end, s->avctx);
    if (ret < 0)
        return ret;
    av_freep(&s->iccp_data);
    if ((ret = av_bprint_finalize(&bp, (char **)&s->iccp_data)) < 0)
        return ret;
    s->iccp_data_len = bp.len;
    return 0;
}

#include <value-results/vive_png_registered_chromaticity.h>
#include <value-results/vive_png_registered_mastering.h>
#include <value-results/vive_png_registered_light.h>
#include <value-results/vive_png_registered_cicp.h>
#include <value-results/vive_png_registered_gamma.h>
#include <value-results/vive_png_registered_color_fields.h>

static int png_color_tag(AVCodecContext *avctx, PNGDecContext *s, uint32_t tag, const GetByteContext *gb)
{
    const uint8_t *p = gb->buffer;
    size_t n = bytestream2_get_bytes_left(gb);
    switch (tag) {
    case MKTAG('s','T','E','R'): {
        struct vive_png_registered_cicp_result v = vive_png_registered_cicp(p,n);
        if (!v.ok)
            return AVERROR_INVALIDDATA;
        if (v.out_primaries < 2)
            s->stereo_mode = v.out_primaries;
        else
            av_log(avctx, AV_LOG_WARNING, "Unknown value in sTER chunk (%d)\n", (int)v.out_primaries);
        break;
    }
    case MKTAG('c','I','C','P'): {
        struct vive_png_registered_cicp_result v = vive_png_registered_cicp(p,n);
        if (!v.ok)
            return AVERROR_INVALIDDATA;
        s->cicp_primaries = v.out_primaries;
        s->cicp_trc = v.out_transfer;
        s->cicp_range = v.out_range;
        s->have_cicp = 1;
        if (v.out_matrix)
            av_log(avctx, AV_LOG_WARNING, "nonzero cICP matrix\n");
        if (v.out_range > 1)
            av_log(avctx, AV_LOG_WARNING, "invalid cICP range: %d\n", (int)v.out_range);
        break;
    }
    case MKTAG('s','R','G','B'):
        s->have_srgb = 1;
        break;
    case MKTAG('c','H','R','M'): {
        struct vive_png_registered_chromaticity_result v = vive_png_registered_chromaticity(p,n);
        if (!v.ok)
            return AVERROR_INVALIDDATA;
        s->white_point[0] = v.out_wp_x; s->white_point[1] = v.out_wp_y;
        s->display_primaries[0][0] = v.out_rx; s->display_primaries[0][1] = v.out_ry;
        s->display_primaries[1][0] = v.out_gx; s->display_primaries[1][1] = v.out_gy;
        s->display_primaries[2][0] = v.out_bx; s->display_primaries[2][1] = v.out_by;
        s->have_chrm = 1;
        break;
    }
    case MKTAG('g','A','M','A'): {
        struct vive_png_registered_gamma_result gamma = vive_png_registered_gamma(p,n);
        if (!gamma.ok)
            return AVERROR_INVALIDDATA;
        s->gamma = gamma.out_exponent;
        char *value = av_asprintf("%d/100000", s->gamma);
        if (!value)
            return AVERROR(ENOMEM);
        av_dict_set(&s->frame_metadata, "gamma", value, AV_DICT_DONT_STRDUP_VAL);
        break;
    }
    case MKTAG('c','L','L','I'):
    case MKTAG('c','L','L','i'): {
        struct vive_png_registered_light_result v = vive_png_registered_light(p,n);
        if (!v.ok) {
            av_log(avctx, AV_LOG_WARNING, "Invalid cLLI chunk size: %zu\n", n);
            break;
        }
        s->clli_max = v.out_maximum;
        s->clli_avg = v.out_average;
        s->have_clli = 1;
        break;
    }
    case MKTAG('m','D','C','V'):
    case MKTAG('m','D','C','v'): {
        struct vive_png_registered_mastering_result v = vive_png_registered_mastering(p,n);
        if (!v.ok) {
            av_log(avctx, AV_LOG_WARNING, "Invalid mDCV chunk size: %zu\n", n);
            break;
        }
        s->mdcv_primaries[0][0] = v.out_rx; s->mdcv_primaries[0][1] = v.out_ry;
        s->mdcv_primaries[1][0] = v.out_gx; s->mdcv_primaries[1][1] = v.out_gy;
        s->mdcv_primaries[2][0] = v.out_bx; s->mdcv_primaries[2][1] = v.out_by;
        s->mdcv_white_point[0] = v.out_wp_x; s->mdcv_white_point[1] = v.out_wp_y;
        s->mdcv_max_lum = v.out_top; s->mdcv_min_lum = v.out_bottom;
        s->have_mdcv = 1;
        break;
    }
    }
    return 0;
}
