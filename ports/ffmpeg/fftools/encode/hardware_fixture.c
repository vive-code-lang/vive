/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Use native FFmpeg buffer references and the actual command helper. Supply
 * a deterministic device inventory because this stock build has no HW drivers. */
#define avcodec_get_hw_config encoder_fixture_hw_config
#define hw_device_get_by_type encoder_fixture_device
#include ENCODER_SOURCE
#undef avcodec_get_hw_config
#undef hw_device_get_by_type

static AVCodecHWConfig configs[4];
static unsigned count;
static HWDevice available;
static unsigned visited, lookups;

const AVCodecHWConfig *encoder_fixture_hw_config(const AVCodec *codec, int index)
{
    visited++;
    return (unsigned)index < count ? &configs[index] : NULL;
}

HWDevice *encoder_fixture_device(enum AVHWDeviceType type)
{
    lookups++;
    return type == available.type ? &available : NULL;
}

static void probe(int which, const AVCodec *codec)
{
    AVCodecContext *c = avcodec_alloc_context3(codec);
    EncoderPriv p = {0};
    AVBufferRef *frames = av_buffer_allocz(sizeof(AVHWFramesContext));
    const unsigned both = AV_CODEC_HW_CONFIG_METHOD_HW_FRAMES_CTX | AV_CODEC_HW_CONFIG_METHOD_HW_DEVICE_CTX;
    av_assert0(c && frames);
    p.e.class = &enc_class;
    p.e.enc_ctx = c;
    c->pix_fmt = AV_PIX_FMT_YUV420P;
    ((AVHWFramesContext *)frames->data)->format = which == 1 ? AV_PIX_FMT_RGB24 : c->pix_fmt;
    available.type = AV_HWDEVICE_TYPE_VULKAN;
    static char device_name[] = "fixture";
    available.name = device_name;
    available.device_ref = av_buffer_alloc(1);
    av_assert0(available.device_ref);
    configs[0] = (AVCodecHWConfig){ .pix_fmt = AV_PIX_FMT_RGB24, .device_type = AV_HWDEVICE_TYPE_CUDA,
                                   .methods = AV_CODEC_HW_CONFIG_METHOD_HW_DEVICE_CTX };
    configs[1] = (AVCodecHWConfig){ .pix_fmt = AV_PIX_FMT_NONE, .device_type = AV_HWDEVICE_TYPE_VULKAN, .methods = both };
    configs[2] = (AVCodecHWConfig){ .pix_fmt = AV_PIX_FMT_YUV420P, .device_type = AV_HWDEVICE_TYPE_VULKAN, .methods = both };
    count = which == 3 ? 1 : 3;
    visited = lookups = 0;
    av_assert0(hw_device_setup_for_encode(&p.e, c, which == 2 ? NULL : frames) == 0);
    int use_frames = !!c->hw_frames_ctx, use_device = !!c->hw_device_ctx;
    av_assert0(use_frames == (which == 0) && use_device == (which == 1 || which == 2));
    av_assert0(!use_frames || c->hw_frames_ctx->data == frames->data);
    av_assert0(!use_device || c->hw_device_ctx->data == available.device_ref->data);
    printf("%d frames=%d device=%d visited=%u lookups=%u refs=%d,%d\n", which, use_frames, use_device,
           visited, lookups, av_buffer_get_ref_count(frames), av_buffer_get_ref_count(available.device_ref));
    avcodec_free_context(&c);
    av_assert0(av_buffer_get_ref_count(frames) == 1 && av_buffer_get_ref_count(available.device_ref) == 1);
    av_buffer_unref(&frames);
    av_buffer_unref(&available.device_ref);
}

int main(void)
{
    const AVCodec *codec = avcodec_find_encoder(AV_CODEC_ID_RAWVIDEO);
    av_assert0(codec);
    for (int i = 0; i < 4; i++) probe(i, codec);
    return 0;
}
