/* SPDX-License-Identifier: LGPL-2.1-or-later */
static const enum AVPixelFormat avc_formats[] = {
    AV_PIX_FMT_NONE,
    AV_PIX_FMT_DXVA2_VLD, AV_PIX_FMT_D3D11VA_VLD, AV_PIX_FMT_D3D11, AV_PIX_FMT_D3D12,
    AV_PIX_FMT_VAAPI, AV_PIX_FMT_VDPAU, AV_PIX_FMT_CUDA, AV_PIX_FMT_VIDEOTOOLBOX, AV_PIX_FMT_VULKAN,
    AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV422P, AV_PIX_FMT_YUV444P, AV_PIX_FMT_GBRP,
    AV_PIX_FMT_YUVJ420P, AV_PIX_FMT_YUVJ422P, AV_PIX_FMT_YUVJ444P,
#define AVC_PLANES(depth) AV_PIX_FMT_YUV420P ## depth, AV_PIX_FMT_YUV422P ## depth, \
                          AV_PIX_FMT_YUV444P ## depth, AV_PIX_FMT_GBRP ## depth
    AVC_PLANES(9), AVC_PLANES(10), AVC_PLANES(12), AVC_PLANES(14)
#undef AVC_PLANES
};

static unsigned avc_format_id(enum AVPixelFormat format)
{
    for (unsigned i = 1; i < FF_ARRAY_ELEMS(avc_formats); i++)
        if (avc_formats[i] == format)
            return i;
    return 0;
}

static int avc_pixel_format(H264Context *h, int force, unsigned capabilities)
{
    const SPS *s = h->ps.sps;
    AVCodecContext *c = h->avctx;
    uint8_t ids[10];
    enum AVPixelFormat offered[FF_ARRAY_ELEMS(ids) + 1];
    uint64_t count, reuse;
    av_assert0(vive_avc_slice_formats(ids, sizeof(ids), s->bit_depth_luma, s->chroma_format_idc,
                                     c->colorspace == AVCOL_SPC_RGB, c->color_range == AVCOL_RANGE_JPEG,
                                     capabilities, avc_format_id(c->pix_fmt), force, &count, &reuse));
    if (!count) {
        av_log(c, AV_LOG_ERROR, "Unsupported bit depth %d\n", s->bit_depth_luma);
        return AVERROR_INVALIDDATA;
    }
    if (reuse)
        return c->pix_fmt;
    for (size_t i = 0; i < count; i++)
        offered[i] = avc_formats[ids[i]];
    offered[count] = AV_PIX_FMT_NONE;
    return ff_get_format(c, offered);
}

static enum AVPixelFormat avc_decoder_pixel_format(H264Context *h, int force)
{
    const unsigned capabilities = CONFIG_H264_DXVA2_HWACCEL | CONFIG_H264_D3D11VA_HWACCEL * 6 |
          CONFIG_H264_D3D12VA_HWACCEL << 3 | CONFIG_H264_VAAPI_HWACCEL << 4 |
          CONFIG_H264_VDPAU_HWACCEL << 5 | CONFIG_H264_NVDEC_HWACCEL << 6 |
          CONFIG_H264_VIDEOTOOLBOX_HWACCEL << 7 | CONFIG_H264_VULKAN_HWACCEL << 8;
    return avc_pixel_format(h, force, capabilities);
}

static void init_dimensions(H264Context *h)
{
    const SPS *s = h->ps.sps;
    uint64_t width, height, left, right, top, bottom, keep;
    av_assert0(vive_avc_slice_dimensions(h->width, h->height, s->crop_left, s->crop_right,
                                        s->crop_top, s->crop_bottom, h->width_from_caller,
                                        h->height_from_caller, &width, &height, &left, &right,
                                        &top, &bottom, &keep));
    h->avctx->coded_width = h->width;
    h->avctx->coded_height = h->height;
    h->avctx->width = width;
    h->avctx->height = height;
    h->crop_left = left;
    h->crop_right = right;
    h->crop_top = top;
    h->crop_bottom = bottom;
    if (!keep)
        h->width_from_caller = h->height_from_caller = 0;
}
