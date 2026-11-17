/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "av1_context_api.h"
#include "av1_picture_formats.h"

typedef struct {
    AVCodecContext *codec;
    enum AVPixelFormat formats[11];
    size_t count;
} ViveAV1Formats;

bool ff_vive_av1c_bad_profile(uint64_t job)
{
    ViveAV1Formats *f = (ViveAV1Formats *)(uintptr_t)job;
    AVCodecContext *c = f->codec;
    AV1DecContext *s = c->priv_data;
    av_log(c, AV_LOG_ERROR, "Unknown AV1 profile %d.\n", s->raw_seq->seq_profile);
    return true;
}

bool ff_vive_av1c_offer(uint64_t job, uint64_t device, uint64_t *cached)
{
    ViveAV1Formats *f = (ViveAV1Formats *)(uintptr_t)job;
    AVCodecContext *c = f->codec;
    static const enum AVPixelFormat hardware[] = {
        AV_PIX_FMT_DXVA2_VLD, AV_PIX_FMT_D3D11VA_VLD, AV_PIX_FMT_D3D11, AV_PIX_FMT_D3D12, AV_PIX_FMT_CUDA,
        AV_PIX_FMT_VAAPI, AV_PIX_FMT_VDPAU, AV_PIX_FMT_VIDEOTOOLBOX, AV_PIX_FMT_VULKAN,
    };
    enum AVPixelFormat value = hardware[device];
    f->formats[f->count++] = value;
    *cached = c->pix_fmt == value;
    return true;
}

bool ff_vive_av1c_reuse(uint64_t job, uint64_t pixel)
{
    ViveAV1Formats *f = (ViveAV1Formats *)(uintptr_t)job;
    AVCodecContext *c = f->codec;
    AV1DecContext *s = c->priv_data;
    s->pix_fmt = av1_surface_formats[pixel];
    return true;
}

bool ff_vive_av1c_choose(uint64_t job, uint64_t pixel, uint64_t *choice, uint64_t *accelerated)
{
    ViveAV1Formats *f = (ViveAV1Formats *)(uintptr_t)job;
    AVCodecContext *c = f->codec;
    f->formats[f->count] = av1_surface_formats[pixel];
    f->formats[f->count+1] = AV_PIX_FMT_NONE;
    *choice = ff_get_format(c, f->formats);
    *accelerated = !!c->hwaccel;
    return true;
}

bool ff_vive_av1c_no_device(uint64_t job)
{
    ViveAV1Formats *f = (ViveAV1Formats *)(uintptr_t)job;
    AVCodecContext *c = f->codec;
    av_log(c, AV_LOG_ERROR, "Your platform doesn't support hardware accelerated AV1 decoding.\n");
    c->pix_fmt = AV_PIX_FMT_NONE;
    return true;
}

bool ff_vive_av1c_save_format(uint64_t job, uint64_t pixel, uint64_t choice)
{
    ViveAV1Formats *f = (ViveAV1Formats *)(uintptr_t)job;
    AVCodecContext *c = f->codec;
    AV1DecContext *s = c->priv_data;
    s->pix_fmt = av1_surface_formats[pixel];
    c->pix_fmt = choice;
    av_log(c, AV_LOG_DEBUG, "AV1 decode get format: %s.\n", av_get_pix_fmt_name(c->pix_fmt));
    return true;
}

static int get_pixel_format(AVCodecContext *c)
{
    AV1DecContext *s = c->priv_data;
    const AV1RawSequenceHeader *seq = s->raw_seq;
    const AV1RawColorConfig *color = &seq->color_config;
    ViveAV1Formats f = {.codec = c};
    uint64_t status;
    unsigned mask = CONFIG_AV1_DXVA2_HWACCEL | (CONFIG_AV1_D3D11VA_HWACCEL * 6) |
                    (CONFIG_AV1_D3D12VA_HWACCEL << 3) | (CONFIG_AV1_NVDEC_HWACCEL << 4) |
                    (CONFIG_AV1_VAAPI_HWACCEL << 5) | (CONFIG_AV1_VDPAU_HWACCEL << 6) |
                    (CONFIG_AV1_VIDEOTOOLBOX_HWACCEL << 7) | (CONFIG_AV1_VULKAN_HWACCEL << 8);
    return vive_av1_select_format((uintptr_t)&f, seq->seq_profile, color->high_bitdepth, color->twelve_bit,
                                  color->mono_chrome, color->subsampling_x, color->subsampling_y,
                                  mask, AVERROR(ENOSYS), &status) ? (int)status : AVERROR_INVALIDDATA;
}
