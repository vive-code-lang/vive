/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vk_pool_api.h>

typedef struct FFVkPoolMemory {
    AVHWDeviceContext *ctx;
    VkMemoryRequirements *req;
    VkMemoryPropertyFlagBits requested;
    const void *chain;
    VkMemoryPropertyFlagBits *flags;
    VkDeviceMemory *memory;
} FFVkPoolMemory;

#define VKPM ((FFVkPoolMemory *)(uintptr_t)s)
#define VKPM_DEV ((VulkanDevicePriv *)VKPM->ctx->hwctx)

bool ff_vkhwp_mem_info(uint64_t s, uint64_t *types, uint64_t *bits, uint64_t *bytes, uint64_t *requested)
{
    *types = VKPM_DEV->mprops.memoryTypeCount;
    *bits = VKPM->req->memoryTypeBits;
    *bytes = VKPM->req->size;
    *requested = VKPM->requested;
    return true;
}

bool ff_vkhwp_mem_type(uint64_t s, uint64_t i, uint64_t *flags, uint64_t *capacity)
{
    const VkMemoryType *type = &VKPM_DEV->mprops.memoryTypes[i];
    *flags = type->propertyFlags;
    *capacity = VKPM_DEV->mprops.memoryHeaps[type->heapIndex].size;
    return true;
}

bool ff_vkhwp_no_type(uint64_t s, uint64_t *status)
{
    av_log(VKPM->ctx, AV_LOG_ERROR, "No memory type found for flags 0x%x\n", VKPM->requested);
    *status = AVERROR(EINVAL);
    return true;
}

bool ff_vkhwp_alloc(uint64_t s, uint64_t i, uint64_t *status)
{
    VkMemoryAllocateInfo info = {
        .sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, .pNext = VKPM->chain,
        .allocationSize = VKPM->req->size, .memoryTypeIndex = i,
    };
    VkResult ret = VKPM_DEV->vkctx.vkfn.AllocateMemory(VKPM_DEV->p.act_dev, &info, VKPM_DEV->p.alloc, VKPM->memory);
    if (ret != VK_SUCCESS)
        av_log(VKPM->ctx, AV_LOG_ERROR, "Failed to allocate memory: %s\n", ff_vk_ret2str(ret));
    *status = ret == VK_SUCCESS ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vkhwp_merge_flags(uint64_t s, uint64_t flags)
{
    *VKPM->flags |= flags;
    return true;
}

static int alloc_mem(AVHWDeviceContext *ctx, VkMemoryRequirements *req,
                     VkMemoryPropertyFlagBits req_flags, const void *alloc_extension,
                     VkMemoryPropertyFlagBits *mem_flags, VkDeviceMemory *mem)
{
    FFVkPoolMemory call = { ctx, req, req_flags, alloc_extension, mem_flags, mem };
    uint64_t status;
    av_assert0(vive_vkhwp_memory((uintptr_t)&call, &status));
    return (int)status;
}
#undef VKPM_DEV
#undef VKPM
