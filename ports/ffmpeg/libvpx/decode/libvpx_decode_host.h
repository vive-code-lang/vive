/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Copyright (c) 2010, Google, Inc. */
#include "libavutil/avassert.h"
#include "vive_libvpx_decode.h"
#include "image_formats.h"

typedef struct VpxDecodeJob {
    VPxContext *ctx;
    AVCodecContext *av;
    AVFrame *picture;
    AVPacket *packet;
    const uint8_t *additional;
    vpx_image_t *images[2];
} VpxDecodeJob;

static VpxDecodeJob *dec_job(uint64_t h) { return (VpxDecodeJob *)(uintptr_t)h; }
static vpx_codec_ctx_t *dec_codec(VpxDecodeJob *j, int alpha)
{
    return alpha ? &j->ctx->decoder_alpha : &j->ctx->decoder;
}

bool ff_vive_vpx_cpu_count(uint64_t *count) { *count = av_cpu_count(); return true; }
bool ff_vive_vpx_dec_pool_drop(uint64_t h) { av_buffer_pool_uninit(&dec_job(h)->ctx->pool); return true; }

bool ff_vive_vpx_dec_pool_new(uint64_t h, uint64_t size, uint64_t *rc)
{
    VPxContext *c = dec_job(h)->ctx;
    c->pool = av_buffer_pool_init(size, av_buffer_allocz);
    c->pool_size = c->pool ? size : 0;
    *rc = c->pool ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_vpx_dec_pool_take(uint64_t h, uint64_t frame, uint64_t *rc)
{
    VPxContext *c = dec_job(h)->ctx;
    vpx_codec_frame_buffer_t *fb = (vpx_codec_frame_buffer_t *)(uintptr_t)frame;
    AVBufferRef *ref = av_buffer_pool_get(c->pool);
    *rc = ref ? 0 : (int64_t)AVERROR(ENOMEM);
    if (ref) {
        fb->priv = ref;
        fb->size = c->pool_size;
        fb->data = ref->data;
    }
    return true;
}

static int get_frame_buffer(void *opaque, size_t size, vpx_codec_frame_buffer_t *frame)
{
    VpxDecodeJob j = { .ctx = opaque };
    uint64_t result;
    av_assert0(vive_libvpx_decoder_buffer((uintptr_t)&j, (uintptr_t)frame, size, j.ctx->pool_size, &result));
    return (int)result;
}

static int release_frame_buffer(void *opaque, vpx_codec_frame_buffer_t *frame)
{
    AVBufferRef *ref = frame->priv;
    av_buffer_unref(&ref);
    return 0;
}

bool ff_vive_vpx_dec_start(uint64_t h, uint64_t alpha, uint64_t threads, uint64_t *rc, uint64_t *external)
{
    VpxDecodeJob *j = dec_job(h);
    vpx_codec_ctx_t *decoder = dec_codec(j, alpha);
    vpx_codec_dec_cfg_t cfg = { .threads = threads };
    av_log(j->av, AV_LOG_INFO, "%s\n", vpx_codec_version_str());
    av_log(j->av, AV_LOG_VERBOSE, "%s\n", vpx_codec_build_config());
    *rc = *external = 0;
    if (vpx_codec_dec_init(decoder, j->ctx->iface, &cfg, 0) != VPX_CODEC_OK) {
        av_log(j->av, AV_LOG_ERROR, "Failed to initialize decoder: %s\n", vpx_codec_error(decoder));
        *rc = (int64_t)AVERROR(EINVAL);
    } else {
        *external = !!(vpx_codec_get_caps(j->ctx->iface) & VPX_CODEC_CAP_EXTERNAL_FRAME_BUFFER);
    }
    return true;
}

bool ff_vive_vpx_dec_external(uint64_t h, uint64_t alpha, uint64_t *rc)
{
    VpxDecodeJob *j = dec_job(h);
    int err = vpx_codec_set_frame_buffer_functions(dec_codec(j, alpha), get_frame_buffer, release_frame_buffer, j->ctx);
    if (err) av_log(j->av, AV_LOG_ERROR, "Failed to set frame buffer.\n");
    *rc = err ? (int64_t)AVERROR_EXTERNAL : 0;
    return true;
}

bool ff_vive_vpx_dec_destroy(uint64_t h, uint64_t alpha) { vpx_codec_destroy(dec_codec(dec_job(h), alpha)); return true; }

static av_cold int vpx_init(AVCodecContext *av, vpx_codec_ctx_t *decoder)
{
    VpxDecodeJob j = { .av = av, .ctx = av->priv_data };
    uint64_t result;
    av_assert0(vive_libvpx_decoder_open((uintptr_t)&j, decoder == &j.ctx->decoder_alpha,
               av->thread_count, MAX_VPX_THREADS, &result));
    return (int)result;
}

bool ff_vive_vpx_dec_alpha(uint64_t h) { dec_job(h)->ctx->has_alpha_channel = 1; return true; }

bool ff_vive_vpx_dec_submit(uint64_t h, uint64_t alpha, uint64_t offset, uint64_t bytes, uint64_t *rc)
{
    VpxDecodeJob *j = dec_job(h);
    vpx_codec_ctx_t *decoder = dec_codec(j, alpha);
    const uint8_t *data = alpha ? j->additional + offset : j->packet->data;
    *rc = 0;
    if (vpx_codec_decode(decoder, data, bytes, NULL, 0) != VPX_CODEC_OK) {
        const char *detail = vpx_codec_error_detail(decoder);
        av_log(j->av, AV_LOG_ERROR, "Failed to decode frame: %s\n", vpx_codec_error(decoder));
        if (detail) av_log(j->av, AV_LOG_ERROR, "  Additional information: %s\n", detail);
        *rc = (int64_t)AVERROR_INVALIDDATA;
    }
    return true;
}

bool ff_vive_vpx_dec_image(uint64_t h, uint64_t alpha, uint64_t *present, uint64_t *sw, uint64_t *sh,
                           uint64_t *dw, uint64_t *dh, uint64_t *depth)
{
    VpxDecodeJob *j = dec_job(h);
    vpx_codec_iter_t iter = NULL;
    vpx_image_t *i = j->images[alpha] = vpx_codec_get_frame(dec_codec(j, alpha), &iter);
    *present = i != NULL;
    *sw = i ? i->w : 0; *sh = i ? i->h : 0;
    *dw = i ? i->d_w : 0; *dh = i ? i->d_h : 0;
    *depth = i ? i->bit_depth : 0;
    return true;
}

bool ff_vive_vpx_dec_format(uint64_t h, uint64_t alpha, uint64_t *rc)
{
    VpxDecodeJob *j = dec_job(h);
    AVCodecContext *av = j->av;
    vpx_image_t *img = j->images[0];

    av->colorspace = libvpx_colors[img->cs];
#if VPX_IMAGE_ABI_VERSION >= 4
    av->color_range = img->range == VPX_CR_FULL_RANGE ? AVCOL_RANGE_JPEG : AVCOL_RANGE_MPEG;
#endif
    uint64_t profile, pixel;
    av_assert0(vive_libvpx_image_format((const uint8_t *)libvpx_layouts, sizeof(libvpx_layouts), img->fmt,
               VPX_IMG_FMT_HIGHBITDEPTH, img->bit_depth, av->colorspace == AVCOL_SPC_RGB, alpha,
               av->codec_id == AV_CODEC_ID_VP9, (uint64_t)(int64_t)av->profile, HAVE_BIGENDIAN, &profile, &pixel));
    av->profile = (int)profile;
    if (pixel != 255) av->pix_fmt = libvpx_pixels[pixel / 2][pixel % 2];
    *rc = pixel == 255;
    return true;
}

bool ff_vive_vpx_dec_resize(uint64_t h, uint64_t w, uint64_t height, uint64_t *rc)
{
    AVCodecContext *av = dec_job(h)->av;
    av_log(av, AV_LOG_INFO, "dimension change! %dx%d -> %dx%d\n", av->width, av->height, (int)w, (int)height);
    *rc = (int64_t)ff_set_dimensions(av, w, height);
    return true;
}

bool ff_vive_vpx_dec_reject(uint64_t h, uint64_t reason, uint64_t *rc)
{
    VpxDecodeJob *j = dec_job(h);
    const vpx_image_t *i = j->images[0], *a = j->images[1];
    *rc = (int64_t)AVERROR_INVALIDDATA;
    if (reason == 0) {
        av_log(j->av, AV_LOG_ERROR, "Display dimensions %dx%d exceed storage %dx%d\n", i->d_w, i->d_h, i->w, i->h);
        *rc = (int64_t)AVERROR_EXTERNAL;
    } else if (reason == 1) {
        av_log(j->av, AV_LOG_ERROR, "Unsupported output colorspace (%d) / bit_depth (%d)\n", i->fmt, i->bit_depth);
    } else {
        av_log(j->av, AV_LOG_ERROR, "Video dimensions %dx%d@%dbpc differ from alpha dimensions %dx%d@%dbpc\n",
               i->d_w, i->d_h, i->bit_depth, a->d_w, a->d_h, a->bit_depth);
    }
    return true;
}

bool ff_vive_vpx_dec_props(uint64_t h, uint64_t *rc)
{
    VpxDecodeJob *j = dec_job(h);
    *rc = (int64_t)ff_decode_frame_props(j->av, j->picture);
    return true;
}

bool ff_vive_vpx_dec_retain(uint64_t h, uint64_t i, uint64_t *rc)
{
    VpxDecodeJob *j = dec_job(h);
    j->picture->buf[i] = av_buffer_ref(j->images[i]->fb_priv);
    *rc = j->picture->buf[i] ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_vpx_dec_allocate(uint64_t h, uint64_t *rc)
{
    VpxDecodeJob *j = dec_job(h);
    *rc = (int64_t)ff_get_buffer(j->av, j->picture, 0);
    return true;
}

bool ff_vive_vpx_dec_publish(uint64_t h, uint64_t alpha, uint64_t copy)
{
    VpxDecodeJob *j = dec_job(h);
    const vpx_image_t *i = j->images[0], *a = j->images[1];
    uint8_t *planes[4] = { i->planes[VPX_PLANE_Y], i->planes[VPX_PLANE_U], i->planes[VPX_PLANE_V],
                           alpha ? a->planes[VPX_PLANE_Y] : NULL };
    int strides[4] = { i->stride[VPX_PLANE_Y], i->stride[VPX_PLANE_U], i->stride[VPX_PLANE_V],
                       alpha ? a->stride[VPX_PLANE_Y] : 0 };
    if (copy)
        av_image_copy2(j->picture->data, j->picture->linesize, planes, strides, j->av->pix_fmt, i->d_w, i->d_h);
    else {
        memcpy(j->picture->data, planes, sizeof(planes));
        memcpy(j->picture->linesize, strides, sizeof(strides));
    }
    return true;
}

static int vpx_decode(AVCodecContext *av, AVFrame *picture, int *got, AVPacket *packet)
{
    VpxDecodeJob j = { .ctx = av->priv_data, .av = av, .picture = picture, .packet = packet };
    size_t size;
    uint64_t result, emitted;
    j.additional = av_packet_get_side_data(packet, AV_PKT_DATA_MATROSKA_BLOCKADDITIONAL, &size);
    av_assert0(vive_libvpx_decode_packet(j.additional, size, (uintptr_t)&j, packet->size, j.ctx->has_alpha_channel,
               av->thread_count, MAX_VPX_THREADS, !!(vpx_codec_get_caps(j.ctx->iface) & VPX_CODEC_CAP_EXTERNAL_FRAME_BUFFER),
               av->width, av->height, &result, &emitted));
    if (emitted) *got = 1;
    return (int)result;
}

static av_cold int vpx_free(AVCodecContext *av)
{
    VpxDecodeJob j = { .ctx = av->priv_data, .av = av };
    av_assert0(vive_libvpx_decoder_close((uintptr_t)&j, j.ctx->has_alpha_channel));
    return 0;
}
