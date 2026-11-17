/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vk_pool_api.h>

typedef struct FFVkPoolBind {
    AVHWFramesContext *hwfc;
    AVVkFrame *frame;
    void *chain;
    size_t stride;
    VkMemoryRequirements2 req;
    VkMemoryDedicatedRequirements dedicated;
    VkBindImageMemoryInfo binds[AV_NUM_DATA_POINTERS];
} FFVkPoolBind;

#define VKPB ((FFVkPoolBind *)(uintptr_t)s)
#define VKPB_DEV ((VulkanDevicePriv *)VKPB->hwfc->device_ctx->hwctx)
#define VKPB_FN (&VKPB_DEV->vkctx.vkfn)
#define VKPB_HW (&VKPB_DEV->p)

bool ff_vkhwp_release_info(uint64_t s, uint64_t *images, uint64_t *capacity)
{
    *images = ff_vk_count_images(VKPB->frame);
    *capacity = FF_ARRAY_ELEMS(VKPB->frame->sem);
    return true;
}
bool ff_vkhwp_sem_present(uint64_t s, uint64_t i, uint64_t *present)
{
    *present = !!VKPB->frame->sem[i];
    return true;
}
bool ff_vkhwp_wait_sems(uint64_t s, uint64_t count)
{
    VkSemaphoreWaitInfo info = { .sType = VK_STRUCTURE_TYPE_SEMAPHORE_WAIT_INFO, .semaphoreCount = count,
                                 .pSemaphores = VKPB->frame->sem, .pValues = VKPB->frame->sem_value };
    VKPB_FN->WaitSemaphores(VKPB_HW->act_dev, &info, UINT64_MAX);
    return true;
}
bool ff_vkhwp_release_private(uint64_t s)
{
    vulkan_free_internal(VKPB->frame);
    return true;
}
bool ff_vkhwp_destroy_image(uint64_t s, uint64_t i)
{
    VKPB_FN->DestroyImage(VKPB_HW->act_dev, VKPB->frame->img[i], VKPB_HW->alloc);
    return true;
}
bool ff_vkhwp_free_mem(uint64_t s, uint64_t i)
{
    VKPB_FN->FreeMemory(VKPB_HW->act_dev, VKPB->frame->mem[i], VKPB_HW->alloc);
    return true;
}
bool ff_vkhwp_destroy_sem(uint64_t s, uint64_t i)
{
    VKPB_FN->DestroySemaphore(VKPB_HW->act_dev, VKPB->frame->sem[i], VKPB_HW->alloc);
    return true;
}
bool ff_vkhwp_free_frame_struct(uint64_t s)
{
    av_free(VKPB->frame);
    return true;
}
static void vulkan_frame_free(AVHWFramesContext *hwfc, AVVkFrame *frame)
{
    FFVkPoolBind call = { .hwfc = hwfc, .frame = frame };
    av_assert0(vive_vkhwp_release_frame((uintptr_t)&call));
}
static void vulkan_frame_free_cb(void *opaque, uint8_t *data)
{
    vulkan_frame_free(opaque, (AVVkFrame *)data);
}

bool ff_vkhwp_bind_policy(uint64_t s, uint64_t *linear, uint64_t *alignment)
{
    *linear = VKPB->frame->tiling == VK_IMAGE_TILING_LINEAR;
    *alignment = VKPB_DEV->props.properties.limits.minMemoryMapAlignment;
    return true;
}
bool ff_vkhwp_has_image(uint64_t s, uint64_t i, uint64_t *present)
{
    *present = !!VKPB->frame->img[i];
    return true;
}
bool ff_vkhwp_requirements(uint64_t s, uint64_t i, uint64_t *bytes, uint64_t *prefers, uint64_t *required)
{
    VkImageMemoryRequirementsInfo2 info = { .sType = VK_STRUCTURE_TYPE_IMAGE_MEMORY_REQUIREMENTS_INFO_2, .image = VKPB->frame->img[i] };
    VKPB->dedicated = (VkMemoryDedicatedRequirements) { .sType = VK_STRUCTURE_TYPE_MEMORY_DEDICATED_REQUIREMENTS };
    VKPB->req = (VkMemoryRequirements2) { .sType = VK_STRUCTURE_TYPE_MEMORY_REQUIREMENTS_2, .pNext = &VKPB->dedicated };
    VKPB_FN->GetImageMemoryRequirements2(VKPB_HW->act_dev, &info, &VKPB->req);
    *bytes = VKPB->req.memoryRequirements.size;
    *prefers = VKPB->dedicated.prefersDedicatedAllocation;
    *required = VKPB->dedicated.requiresDedicatedAllocation;
    return true;
}
bool ff_vkhwp_alloc_image(uint64_t s, uint64_t i, uint64_t bytes, uint64_t linear, uint64_t dedicated, uint64_t *status)
{
    const void *next = (const void *)((uintptr_t)VKPB->chain + i * VKPB->stride);
    VkMemoryDedicatedAllocateInfo ded = { .sType = VK_STRUCTURE_TYPE_MEMORY_DEDICATED_ALLOCATE_INFO,
                                          .pNext = next, .image = VKPB->frame->img[i] };
    VKPB->req.memoryRequirements.size = bytes;
    *status = alloc_mem(VKPB->hwfc->device_ctx, &VKPB->req.memoryRequirements,
                        linear ? VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT : VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT,
                        dedicated ? &ded : next, &VKPB->frame->flags, &VKPB->frame->mem[i]);
    return true;
}
bool ff_vkhwp_record_bind(uint64_t s, uint64_t i, uint64_t bytes)
{
    VKPB->frame->size[i] = bytes;
    VKPB->binds[i] = (VkBindImageMemoryInfo) { .sType = VK_STRUCTURE_TYPE_BIND_IMAGE_MEMORY_INFO,
                                              .image = VKPB->frame->img[i], .memory = VKPB->frame->mem[i] };
    return true;
}
bool ff_vkhwp_bind_all(uint64_t s, uint64_t n, uint64_t *status)
{
    VkResult ret = VKPB_FN->BindImageMemory2(VKPB_HW->act_dev, n, VKPB->binds);
    if (ret != VK_SUCCESS)
        av_log(VKPB->hwfc->device_ctx, AV_LOG_ERROR, "Failed to bind memory: %s\n", ff_vk_ret2str(ret));
    *status = ret == VK_SUCCESS ? 0 : AVERROR_EXTERNAL;
    return true;
}
static int alloc_bind_mem(AVHWFramesContext *hwfc, AVVkFrame *f, void *alloc_pnext, size_t alloc_pnext_stride)
{
    FFVkPoolBind call = { .hwfc = hwfc, .frame = f, .chain = alloc_pnext, .stride = alloc_pnext_stride };
    uint64_t status;
    av_assert0(vive_vkhwp_bind((uintptr_t)&call, &status));
    return (int)status;
}
#undef VKPB_HW
#undef VKPB_FN
#undef VKPB_DEV
#undef VKPB
