/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vulkan_images.h"
#define VKI_BE32(x) (uint8_t)((uint32_t)(x) >> 24), (uint8_t)((uint32_t)(x) >> 16), \
                    (uint8_t)((uint32_t)(x) >> 8), (uint8_t)(x)
#include <vkimg_catalog.h>
#define VKI_PIXELS ((const uint8_t *)vki_pixels), sizeof(vki_pixels)

VkImageAspectFlags ff_vk_aspect_flag(AVFrame *frame, int i)
{
    AVVkFrame *f = (AVVkFrame *)frame->data[0];
    AVHWFramesContext *ctx = (AVHWFramesContext *)frame->hw_frames_ctx->data;
    uint64_t aspect;
    av_assert0(vive_vkimg_aspect(VKI_PIXELS, (unsigned)ctx->sw_format, ff_vk_count_images(f),
                                 av_pix_fmt_count_planes(ctx->sw_format), (unsigned)i,
                                 VK_IMAGE_ASPECT_COLOR_BIT, VK_IMAGE_ASPECT_PLANE_0_BIT, &aspect));
    return aspect;
}
int ff_vk_mt_is_np_rgb(enum AVPixelFormat fmt)
{
    uint64_t rgb;
    av_assert0(vive_vkimg_rgb(VKI_PIXELS, (unsigned)fmt, &rgb)); return rgb;
}
void ff_vk_set_perm(enum AVPixelFormat fmt, int lut[4], int inverse)
{
    uint64_t packed;
    av_assert0(vive_vkimg_perm(VKI_PIXELS, (unsigned)fmt, inverse != 0, &packed));
    for (int i = 0; i < 4; i++) lut[i] = (packed >> (2 * i)) & 3;
}
const char *ff_vk_shader_rep_fmt(enum AVPixelFormat fmt, enum FFVkShaderRepFormat rep)
{
    uint64_t index;
    av_assert0(vive_vkimg_label(VKI_PIXELS, vki_modes, sizeof(vki_modes), (unsigned)fmt,
                                (unsigned)rep, &index));
    return vki_names[index];
}
