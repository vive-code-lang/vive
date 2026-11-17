/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vulkan_loader.h"
#include <vkl_extensions.h>

static inline uint64_t ff_vk_extensions_to_mask(const char *const *names, int count)
{
    uint64_t mask;
    av_assert0(vive_vkl_extensions((uintptr_t)names, (int64_t)count, (uintptr_t)vkl_extensions,
                                   FF_ARRAY_ELEMS(vkl_extensions), &mask));
    return mask;
}

typedef struct VKLDevice {
    AVHWDeviceContext *ctx;
    FFVulkanFunctions *vk;
} VKLDevice;
static inline uintptr_t vkl_resolve(void *opaque, unsigned stages, const char *name)
{
    VKLDevice *job = opaque;
    AVVulkanDeviceContext *hw = job->ctx->hwctx;
    if (stages & 2)
        return (uintptr_t)job->vk->GetDeviceProcAddr(hw->act_dev, name);
    return (uintptr_t)hw->get_proc_addr((stages & 1) ? hw->inst : NULL, name);
}
static inline void vkl_write(void *opaque, size_t offset, uintptr_t proc)
{
    VKLDevice *job = opaque;
    *(PFN_vkVoidFunction *)((uint8_t *)job->vk + offset) = (PFN_vkVoidFunction)proc;
}
static inline void vkl_absent(void *opaque, const char *name)
{
    VKLDevice *job = opaque;
    av_log(job->ctx, AV_LOG_ERROR, "Loader error, function \"%s\" indicated "
           "as supported, but got NULL function pointer!\n", name);
}

static inline int ff_vk_load_functions(AVHWDeviceContext *ctx, FFVulkanFunctions *vk,
                                       uint64_t enabled, int has_inst, int has_dev)
{
#define VKL_FN(i, d, flag, name) { offsetof(FFVulkanFunctions, name), flag, (i) | ((d) << 1), \
                                   { "vk"#name, "vk"#name"EXT", "vk"#name"KHR" } },
    static const VKLFunction functions[] = {
        FN_LIST(VKL_FN)
#ifdef _WIN32
        FN_LIST_WIN32(VKL_FN)
#endif
    };
#undef VKL_FN
    VKLDevice device = { ctx, vk };
    VKLHost host = { &device, vkl_resolve, vkl_write, vkl_absent };
    uint64_t result;
    av_assert0(vive_vkl_load((uintptr_t)&host, (uintptr_t)functions, FF_ARRAY_ELEMS(functions),
                             !!has_inst | (!!has_dev << 1), enabled, FF_VK_EXT_NO_FLAG,
                             AVERROR_EXTERNAL, &result));
    return (int)result;
}
