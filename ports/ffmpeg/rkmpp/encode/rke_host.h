/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg libavcodec/rkmppenc.c, Copyright (c) 2025 Zhao Zhili. */
#include "vive_rkmpp_encode.h"

/* Persistent resources live in the codec. The synchronous job holds the
 * imported buffer, frame and packet while a checked worker handles them. */
typedef struct MppEncodeJob {
    AVCodecContext *avctx;
    AVPacket *out;
    MppFrame frame;
    MppPacket packet;
    MppBuffer imported;
    int linesize[4];
    uint8_t *planes[4];
} MppEncodeJob;

static MppEncodeJob *rke(uint64_t raw) { return (MppEncodeJob *)(uintptr_t)raw; }
static AVCodecContext *codec(uint64_t raw) { return rke(raw)->avctx; }
static RKMPPEncoderContext *encoder(uint64_t raw) { return codec(raw)->priv_data; }

bool ff_vive_rke_inputs(uint64_t j, uint64_t *width, uint64_t *height, uint64_t *pixel,
                        uint64_t *drm, uint64_t *nv12, uint64_t *planar, uint64_t *semi,
                        uint64_t *planar_code, uint64_t *bug)
{
    *width = codec(j)->width;
    *height = codec(j)->height;
    *pixel = codec(j)->pix_fmt;
    *drm = AV_PIX_FMT_DRM_PRIME;
    *nv12 = AV_PIX_FMT_NV12;
    *planar = AV_PIX_FMT_YUV420P;
    *semi = MPP_FMT_YUV420SP;
    *planar_code = MPP_FMT_YUV420P;
    *bug = AVERROR_BUG;
    return true;
}

bool ff_vive_rke_colors(uint64_t j, uint64_t *space, uint64_t *primaries, uint64_t *transfer,
                        uint64_t *range, uint64_t *us, uint64_t *up, uint64_t *ut)
{
    static_assert((int)AVCOL_RANGE_MPEG == (int)MPP_FRAME_RANGE_MPEG &&
                  (int)AVCOL_RANGE_JPEG == (int)MPP_FRAME_RANGE_JPEG &&
                  (int)AVCOL_RANGE_UNSPECIFIED == (int)MPP_FRAME_RANGE_UNSPECIFIED,
                  "MppFrameColorRange must agree with AVColorRange");
    *space = codec(j)->colorspace;
    *primaries = codec(j)->color_primaries;
    *transfer = codec(j)->color_trc;
    *range = codec(j)->color_range;
    *us = AVCOL_SPC_UNSPECIFIED;
    *up = AVCOL_PRI_UNSPECIFIED;
    *ut = AVCOL_TRC_UNSPECIFIED;
    return true;
}

bool ff_vive_rke_rates(uint64_t j, uint64_t *num, uint64_t *den, uint64_t *gop, uint64_t *mode,
                       uint64_t *target, uint64_t *buffer, uint64_t *maximum, uint64_t *minimum, uint64_t *drop)
{
    AVCodecContext *s = codec(j);
    *num = s->framerate.num;
    *den = s->framerate.den;
    *gop = s->gop_size;
    *mode = encoder(j)->rc_mode;
    *target = s->bit_rate;
    *buffer = s->rc_buffer_size;
    *maximum = s->rc_max_rate;
    *minimum = s->rc_min_rate;
    *drop = MPP_ENC_RC_DROP_FRM_DISABLED;
    return true;
}

bool ff_vive_rke_remember(uint64_t j, uint64_t pitch, uint64_t rows)
{
    encoder(j)->mpp_stride = pitch;
    encoder(j)->mpp_height = rows;
    return true;
}

bool ff_vive_rke_format(uint64_t j, uint64_t format)
{
    encoder(j)->pix_fmt = format;
    return true;
}

bool ff_vive_rke_signed(uint64_t j, const uint8_t *key, size_t len, uint64_t value)
{
    mpp_enc_cfg_set_s32(encoder(j)->cfg, (const char *)key, value);
    return true;
}

bool ff_vive_rke_unsigned(uint64_t j, const uint8_t *key, size_t len, uint64_t value)
{
    mpp_enc_cfg_set_u32(encoder(j)->cfg, (const char *)key, value);
    return true;
}

bool ff_vive_rke_support(uint64_t j, uint64_t coding, uint64_t *rc)
{
    *rc = mpp_check_support_format(MPP_CTX_ENC, coding);
    if (*rc)
        av_log(codec(j), AV_LOG_ERROR, "The device doesn't support %s\n", avcodec_get_name(codec(j)->codec_id));
    return true;
}

static int control(uint64_t j, MpiCmd cmd, void *data)
{
    RKMPPEncoderContext *ctx = encoder(j);
    return ctx->mpi->control(ctx->enc, cmd, data);
}

static bool mpp_status(uint64_t j, uint64_t *rc, int status, const char *operation)
{
    if (status)
        av_log(codec(j), AV_LOG_ERROR, "Failed to %s: %d\n", operation, status);
    *rc = status;
    return true;
}

#define RKE_CONTROL(name, expr, log) \
    bool ff_vive_rke_##name(uint64_t j, uint64_t *rc) { return mpp_status(j, rc, expr, log); }
RKE_CONTROL(create, mpp_create(&encoder(j)->enc, &encoder(j)->mpi), "create MPP context")
RKE_CONTROL(new_config, mpp_enc_cfg_init(&encoder(j)->cfg), "initialize config")
RKE_CONTROL(get_config, control(j, MPP_ENC_GET_CFG, encoder(j)->cfg), "get encoder config")
RKE_CONTROL(set_config, control(j, MPP_ENC_SET_CFG, encoder(j)->cfg), "set config")
RKE_CONTROL(group, mpp_buffer_group_get_internal(&encoder(j)->buf_group,
            MPP_BUFFER_TYPE_DRM | MPP_BUFFER_FLAGS_CACHABLE), "create buffer group")
RKE_CONTROL(header_fetch, control(j, MPP_ENC_GET_HDR_SYNC, rke(j)->packet), "get header")
#undef RKE_CONTROL

bool ff_vive_rke_init(uint64_t j, uint64_t coding, uint64_t *rc)
{
    return mpp_status(j, rc, mpp_init(encoder(j)->enc, MPP_CTX_ENC, coding), "initialize MPP context");
}

bool ff_vive_rke_buffer(uint64_t j, uint64_t size, uint64_t *rc)
{
    return mpp_status(j, rc, mpp_buffer_get(encoder(j)->buf_group, &encoder(j)->frame_buf, size),
                      "get frame buffer");
}

bool ff_vive_rke_header_mode(uint64_t j, uint64_t global, uint64_t *rc)
{
    MppEncHeaderMode mode = global ? MPP_ENC_HEADER_MODE_DEFAULT : MPP_ENC_HEADER_MODE_EACH_IDR;
    return mpp_status(j, rc, control(j, MPP_ENC_SET_HEADER_MODE, &mode), "set header mode");
}

bool ff_vive_rke_header_output(uint64_t j, uint64_t capacity, uint64_t *allocated)
{
    uint8_t *p = codec(j)->extradata = av_mallocz(capacity + AV_INPUT_BUFFER_PADDING_SIZE);
    *allocated = !!p;
    if (p) {
        mpp_packet_init(&rke(j)->packet, p, capacity);
        mpp_packet_set_length(rke(j)->packet, 0);
    }
    return true;
}

#define RKE_GET(name, expr) \
    bool ff_vive_rke_##name(uint64_t j, uint64_t *value) { *value = (expr); return true; }
RKE_GET(header_length, codec(j)->extradata_size = mpp_packet_get_length(rke(j)->packet))
RKE_GET(alloc_frame, (encoder(j)->frame = av_frame_alloc()) != NULL)
RKE_GET(size, av_image_get_buffer_size(codec(j)->pix_fmt, encoder(j)->mpp_stride, encoder(j)->mpp_height, 1))
RKE_GET(new_picture, mpp_frame_init(&rke(j)->frame))
RKE_GET(submit, encoder(j)->mpi->encode_put_frame(encoder(j)->enc, rke(j)->frame))
RKE_GET(next, ff_encode_get_frame(codec(j), encoder(j)->frame))
RKE_GET(eof_state, encoder(j)->eof_sent)
#undef RKE_GET

#define RKE_RELEASE(name, member, drop) \
    bool ff_vive_rke_##name(uint64_t j) { drop(encoder(j)->member); encoder(j)->member = NULL; return true; }
RKE_RELEASE(destroy, enc, mpp_destroy)
RKE_RELEASE(free_config, cfg, mpp_enc_cfg_deinit)
RKE_RELEASE(free_buffer, frame_buf, mpp_buffer_put)
RKE_RELEASE(free_group, buf_group, mpp_buffer_group_put)
#undef RKE_RELEASE

#define RKE_ACT(name, expr) \
    bool ff_vive_rke_##name(uint64_t j) { expr; return true; }
RKE_ACT(reset, encoder(j)->mpi->reset(encoder(j)->enc))
RKE_ACT(mark_eos, encoder(j)->eof_sent = true)
RKE_ACT(free_frame, av_frame_free(&encoder(j)->frame))
RKE_ACT(unref, av_frame_unref(encoder(j)->frame))
RKE_ACT(release_picture, if (rke(j)->frame) mpp_frame_deinit(&rke(j)->frame))
RKE_ACT(finish_packet, mpp_packet_deinit(&rke(j)->packet))
RKE_ACT(begin_write, mpp_buffer_sync_begin(encoder(j)->frame_buf))
RKE_ACT(end_write, mpp_buffer_sync_end(encoder(j)->frame_buf))
RKE_ACT(assign_pixels, mpp_frame_set_buffer(rke(j)->frame, encoder(j)->frame_buf))
RKE_ACT(key_flag, rke(j)->out->flags |= AV_PKT_FLAG_KEY)
#undef RKE_ACT

bool ff_vive_rke_input(uint64_t j, uint64_t *have, uint64_t *hardware)
{
    const AVFrame *f = encoder(j)->frame;
    *have = !!f->buf[0];
    *hardware = f->format == AV_PIX_FMT_DRM_PRIME;
    return true;
}

bool ff_vive_rke_hw_layout(uint64_t j, uint64_t *ok, uint64_t *pitch, uint64_t *offset,
                           uint64_t *old_pitch, uint64_t *old_rows)
{
    const AVFrame *f = encoder(j)->frame;
    const AVHWFramesContext *hw = f->hw_frames_ctx ? (const AVHWFramesContext *)f->hw_frames_ctx->data : NULL;
    const AVDRMFrameDescriptor *desc = (const AVDRMFrameDescriptor *)f->data[0];
    *ok = hw && hw->sw_format == AV_PIX_FMT_NV12;
    *pitch = *ok ? desc->layers[0].planes[0].pitch : 0;
    *offset = *ok ? desc->layers[0].planes[1].offset : 0;
    *old_pitch = encoder(j)->mpp_stride;
    *old_rows = encoder(j)->mpp_height;
    return true;
}

bool ff_vive_rke_frame_strides(uint64_t j, uint64_t pitch, uint64_t rows)
{
    mpp_frame_set_hor_stride(rke(j)->frame, pitch);
    mpp_frame_set_ver_stride(rke(j)->frame, rows);
    return true;
}

bool ff_vive_rke_import_buffer(uint64_t j, uint64_t *rc)
{
    const AVDRMFrameDescriptor *desc = (const AVDRMFrameDescriptor *)encoder(j)->frame->data[0];
    MppBufferInfo info = { .type = MPP_BUFFER_TYPE_DRM, .size = desc->objects[0].size, .fd = desc->objects[0].fd };
    rke(j)->imported = NULL;
    *rc = mpp_buffer_import(&rke(j)->imported, &info);
    return true;
}

bool ff_vive_rke_assign_import(uint64_t j)
{
    mpp_frame_set_buffer(rke(j)->frame, rke(j)->imported);
    mpp_buffer_put(rke(j)->imported);
    return true;
}

bool ff_vive_rke_plane_pointers(uint64_t j, uint64_t *rc)
{
    RKMPPEncoderContext *ctx = encoder(j);
    void *data = mpp_buffer_get_ptr(ctx->frame_buf);
    int fmt = ctx->frame->format;
    int ret = av_image_fill_linesizes(rke(j)->linesize, fmt, ctx->mpp_stride);
    if (ret >= 0)
        ret = av_image_fill_pointers(rke(j)->planes, fmt, ctx->mpp_height, data, rke(j)->linesize);
    *rc = ret;
    return true;
}

bool ff_vive_rke_copy_planes(uint64_t j)
{
    AVFrame *f = encoder(j)->frame;
    av_image_copy2(rke(j)->planes, rke(j)->linesize, f->data, f->linesize, f->format, f->width, f->height);
    return ff_vive_rke_frame_strides(j, encoder(j)->mpp_stride, encoder(j)->mpp_height);
}

bool ff_vive_rke_describe(uint64_t j)
{
    const AVFrame *f = encoder(j)->frame;
    MppFrame pic = rke(j)->frame;
    mpp_frame_set_fmt(pic, encoder(j)->pix_fmt);
    mpp_frame_set_width(pic, f->width);
    mpp_frame_set_height(pic, f->height);
    mpp_frame_set_pts(pic, av_rescale_q(f->pts, codec(j)->time_base, RKMPP_TIME_BASE));
    return true;
}

bool ff_vive_rke_eos_picture(uint64_t j)
{
    mpp_frame_set_buffer(rke(j)->frame, NULL);
    mpp_frame_set_eos(rke(j)->frame, 1);
    return true;
}

bool ff_vive_rke_get(uint64_t j, uint64_t *rc, uint64_t *ready)
{
    MppPacket packet = NULL;
    *rc = encoder(j)->mpi->encode_get_packet(encoder(j)->enc, &packet);
    rke(j)->packet = packet;
    *ready = !!packet;
    return true;
}

bool ff_vive_rke_packet_layout(uint64_t j, uint64_t *eos, uint64_t *size, uint64_t *data)
{
    MppPacket p = rke(j)->packet;
    *eos = mpp_packet_get_eos(p);
    *size = *eos ? 0 : mpp_packet_get_length(p);
    *data = !*eos && mpp_packet_get_pos(p);
    return true;
}

bool ff_vive_rke_output_buffer(uint64_t j, uint64_t size, uint64_t *rc)
{
    *rc = ff_get_encode_buffer(codec(j), rke(j)->out, size, 0);
    return true;
}

bool ff_vive_rke_copy(uint64_t j, uint64_t size)
{
    return vive_rke_payload(mpp_packet_get_pos(rke(j)->packet), size, rke(j)->out->data, size);
}

bool ff_vive_rke_clock(uint64_t j, uint64_t *pts, uint64_t *dts)
{
    *pts = mpp_packet_get_pts(rke(j)->packet);
    *dts = mpp_packet_get_dts(rke(j)->packet);
    return true;
}

bool ff_vive_rke_stamp(uint64_t j, uint64_t pts, uint64_t dts)
{
    rke(j)->out->pts = av_rescale_q(pts, RKMPP_TIME_BASE, codec(j)->time_base);
    rke(j)->out->dts = av_rescale_q(dts, RKMPP_TIME_BASE, codec(j)->time_base);
    return true;
}

bool ff_vive_rke_key(uint64_t j, uint64_t *rc, uint64_t *intra)
{
    MppMeta meta = mpp_packet_get_meta(rke(j)->packet);
    int key = 0;
    *rc = meta ? mpp_meta_get_s32(meta, KEY_OUTPUT_INTRA, &key) : AVERROR_EXTERNAL;
    if (*rc)
        av_log(codec(j), AV_LOG_ERROR, "%s\n", meta ? "Failed to get key frame info" : "Failed to get meta from mpp packet");
    *intra = key;
    return true;
}

static av_cold int rkmpp_init_encoder(AVCodecContext *avctx)
{
    MppEncodeJob job = { .avctx = avctx };
    MppCodingType coding = avctx->codec_id == AV_CODEC_ID_H264 ? MPP_VIDEO_CodingAVC : MPP_VIDEO_CodingHEVC;
    uint64_t status;
    if (!vive_rke_open((uintptr_t)&job, coding, avctx->pix_fmt == AV_PIX_FMT_DRM_PRIME,
                       avctx->flags & AV_CODEC_FLAG_GLOBAL_HEADER, AVERROR_EXTERNAL, AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)status;
}

static av_cold int rkmpp_close_encoder(AVCodecContext *avctx)
{
    MppEncodeJob job = { .avctx = avctx };
    RKMPPEncoderContext *ctx = avctx->priv_data;
    return vive_rke_close((uintptr_t)&job, !!ctx->enc, !!ctx->cfg, !!ctx->frame_buf, !!ctx->buf_group) ? 0 : AVERROR_BUG;
}

static int rkmpp_receive(AVCodecContext *avctx, AVPacket *pkt)
{
    MppEncodeJob job = { .avctx = avctx, .out = pkt };
    uint64_t status;
    if (!vive_rke_receive((uintptr_t)&job, AVERROR(EINVAL), AVERROR_EXTERNAL, AVERROR_EOF, &status))
        return AVERROR_BUG;
    return (int)status;
}

static av_cold void rkmpp_flush(AVCodecContext *avctx)
{
    MppEncodeJob job = { .avctx = avctx };
    av_assert0(vive_rke_flush((uintptr_t)&job));
}

