/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The device boundary is MppApi. Use SDK frames, packets, metadata and host
 * memory while recording the configuration and all visible samples. */
#include <rockchip/rk_mpi.h>
#include "libavcodec/avcodec.h"
#include "libavutil/hwcontext.h"
#include "libavutil/hwcontext_drm.h"
#undef NDEBUG
#include <assert.h>
#include <stdio.h>
#include <string.h>

__typeof__(mpp_check_support_format) __wrap_mpp_check_support_format;
__typeof__(mpp_enc_cfg_set_s32) __wrap_mpp_enc_cfg_set_s32;
__typeof__(mpp_enc_cfg_set_u32) __wrap_mpp_enc_cfg_set_u32;
__typeof__(mpp_buffer_group_get) __wrap_mpp_buffer_group_get;
__typeof__(mpp_buffer_import_with_tag) __wrap_mpp_buffer_import_with_tag;
__typeof__(mpp_buffer_get_with_tag) __wrap_mpp_buffer_get_with_tag;
__typeof__(mpp_create) __wrap_mpp_create;
__typeof__(mpp_init) __wrap_mpp_init;
__typeof__(mpp_destroy) __wrap_mpp_destroy;

enum Fault { OK, Unsupported, Create, Init, GetCfg, SetCfg, Header, EmptyHeader,
             Put, EmptyOutput, MissingKey };
static enum Fault fault;
static unsigned calls, pictures, packets, live, pending, end;
static int64_t timestamp;
static uint8_t payload[24];
static MppBufferGroup simulation;


static void word(int64_t value) { assert(fwrite(&value, sizeof(value), 1, stdout) == 1); }

MPP_RET __wrap_mpp_check_support_format(MppCtxType type, MppCodingType coding)
{
    word(type); word(coding);
    return fault == Unsupported ? MPP_NOK : MPP_OK;
}

static MPP_RET control(MppCtx ctx, MpiCmd cmd, MppParam arg)
{
    word(cmd);
    if ((cmd == MPP_ENC_GET_CFG && fault == GetCfg) || (cmd == MPP_ENC_SET_CFG && fault == SetCfg))
        return MPP_NOK;
    if (cmd == MPP_ENC_SET_HEADER_MODE)
        word(*(MppEncHeaderMode *)arg);
    if (cmd == MPP_ENC_GET_HDR_SYNC) {
        if (fault == Header)
            return MPP_NOK;
        if (fault != EmptyHeader) {
            memcpy(mpp_packet_get_pos(arg), "hdr", 3);
            mpp_packet_set_length(arg, 3);
        }
    }
    return MPP_OK;
}

MPP_RET __wrap_mpp_enc_cfg_set_s32(MppEncCfg cfg, const char *name, RK_S32 value)
{
    puts(name); word(1); word(value); return MPP_OK;
}
MPP_RET __wrap_mpp_enc_cfg_set_u32(MppEncCfg cfg, const char *name, RK_U32 value)
{
    puts(name); word(0); word(value); return MPP_OK;
}

MPP_RET __real_mpp_buffer_group_get(MppBufferGroup *, MppBufferType, MppBufferMode, const char *, const char *);
MPP_RET __wrap_mpp_buffer_group_get(MppBufferGroup *group, MppBufferType type, MppBufferMode mode,
                                   const char *tag, const char *caller)
{
    word(type); word(mode);
    return __real_mpp_buffer_group_get(group, MPP_BUFFER_TYPE_NORMAL, mode, tag, caller);
}

// The SDK's simulation allocator imports user memory. Each session has
// at most one input picture in flight.
__typeof__(mpp_buffer_import_with_tag) __real_mpp_buffer_import_with_tag;
MPP_RET __wrap_mpp_buffer_get_with_tag(MppBufferGroup group, MppBuffer *out, size_t size,
                                       const char *tag, const char *caller)
{
    static uint8_t data[96 * 48];
    MppBufferInfo input = { .type = MPP_BUFFER_TYPE_NORMAL, .size = size, .ptr = data };
    assert(size <= sizeof(data));
    memset(data, 71, size);
    word(size);
    return __real_mpp_buffer_import_with_tag(simulation, &input, out, tag, caller);
}

MPP_RET __wrap_mpp_buffer_import_with_tag(MppBufferGroup group, MppBufferInfo *info, MppBuffer *out,
                                         const char *tag, const char *caller)
{
    word(info->type); word(info->fd); word(info->size);
    return __wrap_mpp_buffer_get_with_tag(group, out, info->size, tag, caller);
}

static MPP_RET submit(MppCtx ctx, MppFrame frame)
{
    assert(!pending);
    end = mpp_frame_get_eos(frame);
    word(end);
    if (!end) {
        int width = mpp_frame_get_width(frame), height = mpp_frame_get_height(frame);
        int pitch = mpp_frame_get_hor_stride(frame), rows = mpp_frame_get_ver_stride(frame);
        int fmt = mpp_frame_get_fmt(frame);
        const uint8_t *data = mpp_buffer_get_ptr(mpp_frame_get_buffer(frame));
        int planar = fmt == MPP_FMT_YUV420P;
        timestamp = mpp_frame_get_pts(frame);
        word(timestamp); word(width); word(height); word(pitch); word(rows); word(fmt);
        assert(width == 34 && height == 18 && pitch >= width && rows >= height);
        for (int plane = 0; plane < (planar ? 3 : 2); plane++) {
            int w = width >> (planar && plane), stride = pitch >> (planar && plane);
            for (int y = 0; y < (height >> !!plane); y++)
                assert(fwrite(data + stride * y, w, 1, stdout) == 1);
            data += stride * (rows >> !!plane);
        }
        pictures++;
    }
    if (fault == Put)
        return MPP_NOK;
    pending = 1;
    return MPP_OK;
}

static MPP_RET receive(MppCtx ctx, MppPacket *packet)
{
    if (!pending)
        return MPP_ERR_TIMEOUT;
    pending = 0;
    for (int i = 0; i < sizeof(payload); i++)
        payload[i] = i + pictures * 27;
    assert(mpp_packet_init(packet, payload, sizeof(payload)) == MPP_OK);
    if (end)
        mpp_packet_set_eos(*packet);
    if (fault == EmptyOutput)
        mpp_packet_set_length(*packet, 0);
    if (fault != MissingKey)
        mpp_meta_set_s32(mpp_packet_get_meta(*packet), KEY_OUTPUT_INTRA, pictures & 1);
    mpp_packet_set_pts(*packet, timestamp);
    mpp_packet_set_dts(*packet, (pictures & 1) ? 0 : timestamp - 40000);
    return MPP_OK;
}

static MPP_RET reset(MppCtx ctx) { word(90); pending = end = 0; return MPP_OK; }
static MppApi device = { .control = control, .reset = reset, .encode_put_frame = submit,
                         .encode_get_packet = receive };

MPP_RET __wrap_mpp_create(MppCtx *ctx, MppApi **api)
{
    if (fault == Create)
        return MPP_NOK;
    *api = &device;
    *ctx = &live;
    live++;
    return MPP_OK;
}
MPP_RET __wrap_mpp_init(MppCtx ctx, MppCtxType type, MppCodingType coding)
{
    word(type); word(coding); return fault == Init ? MPP_NOK : MPP_OK;
}
MPP_RET __wrap_mpp_destroy(MppCtx ctx) { word(91); assert(live == 1); live--; return MPP_OK; }

static AVFrame *picture(enum AVPixelFormat format, int n)
{
    AVFrame *f = av_frame_alloc();
    f->width = 34;
    f->height = 18;
    f->format = format;
    f->pts = n - 1;
    if (format == AV_PIX_FMT_DRM_PRIME) {
        int pitch = 64 + 16*n;
        f->hw_frames_ctx = av_buffer_allocz(sizeof(AVHWFramesContext));
        ((AVHWFramesContext *)f->hw_frames_ctx->data)->sw_format = AV_PIX_FMT_NV12;
        f->buf[0] = av_buffer_allocz(sizeof(AVDRMFrameDescriptor));
        f->data[0] = f->buf[0]->data;
        AVDRMFrameDescriptor *desc = (AVDRMFrameDescriptor *)f->data[0];
        desc->layers[0].planes[0].pitch = pitch;
        desc->layers[0].planes[1].offset = pitch * 32;
        desc->objects[0].size = pitch * 48;
        desc->objects[0].fd = 13;
    } else {
        assert(!av_frame_get_buffer(f, 0));
        for (int k = 0; f->buf[k]; k++)
            for (size_t i = 0; i < f->buf[k]->size; i++)
                f->buf[k]->data[i] = i * 71 + n;
    }
    return f;
}

static void session(const char *name, int fmt, int global)
{
    const AVCodec *encoder = avcodec_find_encoder_by_name(name);
    AVCodecContext *c = avcodec_alloc_context3(encoder);
    AVPacket *pkt = av_packet_alloc();
    assert(encoder && c && pkt);
    c->pix_fmt = fmt;
    c->width = 34;
    c->height = 18;
    c->time_base = (AVRational){1,25};
    if (global) {
        c->flags |= AV_CODEC_FLAG_GLOBAL_HEADER;
        c->framerate = (AVRational){25,1};
        c->color_primaries = AVCOL_PRI_BT709;
        c->color_trc = AVCOL_TRC_BT709;
        c->colorspace = AVCOL_SPC_BT709;
        c->color_range = AVCOL_RANGE_JPEG;
        c->bit_rate = 200000;
        c->rc_max_rate = 900000;
        c->rc_min_rate = 10000;
        c->rc_buffer_size = fmt == AV_PIX_FMT_NV12 ? 500000 : 20000000;
    }
    int rc = avcodec_open2(c, encoder, NULL);
    word(rc);
    calls++;
    if (!rc) {
        word(c->extradata_size);
        if (c->extradata_size)
            assert(fwrite(c->extradata, c->extradata_size, 1, stdout) == 1);
        for (int n = 0; n < 4; n++) {
            AVFrame *f = n < 3 ? picture(fmt, n) : NULL;
            rc = avcodec_send_frame(c, f);
            av_frame_free(&f);
            word(rc);
            if (rc < 0) break;
            rc = avcodec_receive_packet(c, pkt);
            word(rc);
            if (rc < 0) break;
            packets++;
            word(pkt->flags); word(pkt->pts); word(pkt->dts); word(pkt->size);
            assert(fwrite(pkt->data, pkt->size, 1, stdout) == 1);
            av_packet_unref(pkt);
        }
        avcodec_flush_buffers(c);
    }
    assert(fault != OK || rc == AVERROR_EOF);
    avcodec_free_context(&c);
    av_packet_free(&pkt);
    assert(!live);
}

int main(void)
{
    const int formats[] = {AV_PIX_FMT_NV12, AV_PIX_FMT_YUV420P, AV_PIX_FMT_DRM_PRIME};
    av_log_set_level(AV_LOG_QUIET);
    assert(mpp_buffer_group_get_external(&simulation, MPP_BUFFER_TYPE_NORMAL) == MPP_OK);
    for (int codec = 0; codec < 2; codec++) {
        const char *name = codec ? "hevc_rkmpp" : "h264_rkmpp";
        for (int i = 0; i < 3; i++) {
            fault = OK;
            session(name, formats[i], 0);
            for (fault = OK; fault <= MissingKey; fault++)
                session(name, formats[i], 1);
        }
    }
    mpp_buffer_group_put(simulation);
    assert(packets == 36);
    fprintf(stderr, "sessions=%u pictures=%u packets=%u\n", calls, pictures, packets);
    return 0;
}

