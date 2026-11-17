/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include <vive_ffplay_renderer.h>
#include <ffplay_renderer_abi.h>

bool ffplay_vkd_allocate_shell(uint64_t *address)
{
#if HAVE_FFPLAY_VULKAN_RENDERER
    *address = (uintptr_t)av_mallocz(sizeof(RendererContext));
#else
    *address = 0;
#endif
    return true;
}
bool ffplay_vkd_install_api(uint64_t address)
{
#if HAVE_FFPLAY_VULKAN_RENDERER
    RendererContext *ctx = (void *)(uintptr_t)address;
    ctx->api = (VkRenderer){ .class=&vulkan_renderer_class, .get_hw_dev=get_hw_dev, .create=create,
                             .display=display, .resize=resize, .destroy=destroy };
#endif
    return true;
}
VkRenderer *vk_get_renderer(void)
{
    uint64_t address;
    av_assert0(vive_play_vk_factory(HAVE_FFPLAY_VULKAN_RENDERER, &address));
    return (VkRenderer *)(uintptr_t)address;
}
