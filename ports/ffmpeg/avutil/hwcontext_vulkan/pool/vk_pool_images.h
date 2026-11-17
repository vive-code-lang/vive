/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vk_pool_api.h>

typedef struct FFVkPoolImage {
    AVHWFramesContext *hwfc;
    AVVkFrame *frame;
    AVVkFrame **out;
    VkImageTiling tiling;
    VkImageUsageFlagBits usage;
    VkImageCreateFlags flags;
    int layers;
    void *chain;
    VkExportMemoryAllocateInfo allocations[AV_NUM_DATA_POINTERS];
} FFVkPoolImage;
#define VKPI ((FFVkPoolImage *)(uintptr_t)s)
#define VKPI_FC ((AVVulkanFramesContext *)VKPI->hwfc->hwctx)
#define VKPI_DEV ((VulkanDevicePriv *)VKPI->hwfc->device_ctx->hwctx)
#define VKPI_HW (&VKPI_DEV->p)
#define VKPI_FN (&VKPI_DEV->vkctx.vkfn)

bool ff_vkhwp_create_caps(uint64_t s, uint64_t *queues, uint64_t *exportable, uint64_t *enabled)
{
    *queues = VKPI_DEV->nb_img_qfs;
    *exportable = !!(VKPI_DEV->ext_sem_props_opaque.externalSemaphoreFeatures & VK_EXTERNAL_SEMAPHORE_FEATURE_EXPORTABLE_BIT);
    *enabled = !!(VKPI_DEV->vkctx.extensions & (FF_VK_EXT_EXTERNAL_WIN32_SEM | FF_VK_EXT_EXTERNAL_FD_SEM));
    return true;
}
bool ff_vkhwp_allocate_frame(uint64_t s, uint64_t *status)
{
    VKPI->frame = av_vk_frame_alloc();
    if (!VKPI->frame)
        av_log(VKPI->hwfc->device_ctx, AV_LOG_ERROR, "Unable to allocate memory for AVVkFrame!\n");
    *status = VKPI->frame ? 0 : AVERROR(ENOMEM);
    return true;
}
bool ff_vkhwp_image_format(uint64_t s, uint64_t i, uint64_t *fmt)
{
    *fmt = VKPI_FC->format[i];
    return true;
}
bool ff_vkhwp_create_image(uint64_t s, uint64_t i, uint64_t fmt, uint64_t shared, uint64_t *status)
{
    VkImageCreateInfo info = {
        .sType = VK_STRUCTURE_TYPE_IMAGE_CREATE_INFO, .pNext = VKPI->chain, .imageType = VK_IMAGE_TYPE_2D,
        .format = fmt, .extent.depth = 1, .mipLevels = 1, .arrayLayers = VKPI->layers,
        .flags = VKPI->flags, .tiling = VKPI->tiling, .initialLayout = VK_IMAGE_LAYOUT_UNDEFINED,
        .usage = VKPI->usage, .samples = VK_SAMPLE_COUNT_1_BIT,
        .pQueueFamilyIndices = VKPI_DEV->img_qfs, .queueFamilyIndexCount = VKPI_DEV->nb_img_qfs,
        .sharingMode = shared ? VK_SHARING_MODE_CONCURRENT : VK_SHARING_MODE_EXCLUSIVE,
    };
    get_plane_wh(&info.extent.width, &info.extent.height, VKPI->hwfc->sw_format, VKPI->hwfc->width, VKPI->hwfc->height, i);
    VkResult ret = VKPI_FN->CreateImage(VKPI_HW->act_dev, &info, VKPI_HW->alloc, &VKPI->frame->img[i]);
    if (ret != VK_SUCCESS)
        av_log(VKPI->hwfc->device_ctx, AV_LOG_ERROR, "Image creation failure: %s\n", ff_vk_ret2str(ret));
    *status = ret == VK_SUCCESS ? 0 : AVERROR(EINVAL);
    return true;
}
bool ff_vkhwp_create_sem(uint64_t s, uint64_t i, uint64_t exporting, uint64_t *status)
{
    VkExportSemaphoreCreateInfo ext = {
        .sType = VK_STRUCTURE_TYPE_EXPORT_SEMAPHORE_CREATE_INFO,
#ifdef _WIN32
        .handleTypes = IsWindows8OrGreater() ? VK_EXTERNAL_SEMAPHORE_HANDLE_TYPE_OPAQUE_WIN32_BIT : VK_EXTERNAL_SEMAPHORE_HANDLE_TYPE_OPAQUE_WIN32_KMT_BIT,
#else
        .handleTypes = VK_EXTERNAL_SEMAPHORE_HANDLE_TYPE_OPAQUE_FD_BIT,
#endif
    };
    VkSemaphoreTypeCreateInfo type = {
        .sType = VK_STRUCTURE_TYPE_SEMAPHORE_TYPE_CREATE_INFO, .semaphoreType = VK_SEMAPHORE_TYPE_TIMELINE,
        .pNext = exporting ? &ext : NULL,
    };
    VkSemaphoreCreateInfo info = { .sType = VK_STRUCTURE_TYPE_SEMAPHORE_CREATE_INFO, .pNext = &type };
    VkResult ret = VKPI_FN->CreateSemaphore(VKPI_HW->act_dev, &info, VKPI_HW->alloc, &VKPI->frame->sem[i]);
    if (ret != VK_SUCCESS)
        av_log(VKPI_HW, AV_LOG_ERROR, "Failed to create semaphore: %s\n", ff_vk_ret2str(ret));
    *status = ret == VK_SUCCESS ? 0 : AVERROR_EXTERNAL;
    return true;
}
bool ff_vkhwp_set_tracking(uint64_t s, uint64_t i, uint64_t shared)
{
    VKPI->frame->queue_family[i] = shared ? VK_QUEUE_FAMILY_IGNORED : VKPI_DEV->img_qfs[0];
    VKPI->frame->layout[i] = VK_IMAGE_LAYOUT_UNDEFINED;
    VKPI->frame->access[i] = 0;
    VKPI->frame->sem_value[i] = 0;
    return true;
}
bool ff_vkhwp_finish_frame(uint64_t s)
{
    VKPI->frame->flags = 0;
    VKPI->frame->tiling = VKPI->tiling;
    *VKPI->out = VKPI->frame;
    return true;
}
bool ff_vkhwp_discard(uint64_t s)
{
    vulkan_frame_free(VKPI->hwfc, VKPI->frame);
    return true;
}
static int create_frame(AVHWFramesContext *hwfc, AVVkFrame **frame, VkImageTiling tiling,
                        VkImageUsageFlagBits usage, VkImageCreateFlags flags, int nb_layers, void *create_pnext)
{
    FFVkPoolImage call = { .hwfc = hwfc, .out = frame, .tiling = tiling, .usage = usage,
                           .flags = flags, .layers = nb_layers, .chain = create_pnext };
    uint64_t status;
    av_assert0(vive_vkhwp_create((uintptr_t)&call, &status));
    return (int)status;
}

bool ff_vkhwp_export_caps(uint64_t s, uint64_t *opaque_ok, uint64_t *opaque, uint64_t *dma_ok, uint64_t *dma, uint64_t *drm)
{
#ifdef _WIN32
    *opaque_ok = !!(VKPI_DEV->vkctx.extensions & FF_VK_EXT_EXTERNAL_WIN32_MEMORY);
    *opaque = IsWindows8OrGreater() ? VK_EXTERNAL_MEMORY_HANDLE_TYPE_OPAQUE_WIN32_BIT : VK_EXTERNAL_MEMORY_HANDLE_TYPE_OPAQUE_WIN32_KMT_BIT;
    *dma_ok = 0;
#else
    *opaque_ok = !!(VKPI_DEV->vkctx.extensions & FF_VK_EXT_EXTERNAL_FD_MEMORY);
    *opaque = VK_EXTERNAL_MEMORY_HANDLE_TYPE_OPAQUE_FD_BIT;
    *dma_ok = !!(VKPI_DEV->vkctx.extensions & FF_VK_EXT_EXTERNAL_DMABUF_MEMORY);
#endif
    *dma = VK_EXTERNAL_MEMORY_HANDLE_TYPE_DMA_BUF_BIT_EXT;
    *drm = VKPI_FC->tiling == VK_IMAGE_TILING_DRM_FORMAT_MODIFIER_EXT;
    return true;
}
bool ff_vkhwp_modifier_list(uint64_t s, uint64_t *ptr, uint64_t *count)
{
    const VkImageDrmFormatModifierListCreateInfoEXT *list = ff_vk_find_struct(VKPI_FC->create_pnext, VK_STRUCTURE_TYPE_IMAGE_DRM_FORMAT_MODIFIER_LIST_CREATE_INFO_EXT);
    *ptr = (uintptr_t)list;
    *count = list ? list->drmFormatModifierCount : 0;
    return true;
}
bool ff_vkhwp_probe(uint64_t s, uint64_t kind, uint64_t modlist, uint64_t i, uint64_t *success, uint64_t *compatible)
{
    const VkImageDrmFormatModifierListCreateInfoEXT *list = (const void *)(uintptr_t)modlist;
    VkPhysicalDeviceImageDrmFormatModifierInfoEXT drm = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_IMAGE_DRM_FORMAT_MODIFIER_INFO_EXT,
        .drmFormatModifier = list ? list->pDrmFormatModifiers[i] : 0,
        .pQueueFamilyIndices = VKPI_DEV->img_qfs, .queueFamilyIndexCount = VKPI_DEV->nb_img_qfs,
        .sharingMode = VKPI_DEV->nb_img_qfs > 1 ? VK_SHARING_MODE_CONCURRENT : VK_SHARING_MODE_EXCLUSIVE,
    };
    VkPhysicalDeviceExternalImageFormatInfo ext = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_EXTERNAL_IMAGE_FORMAT_INFO, .handleType = kind, .pNext = list ? &drm : NULL,
    };
    VkPhysicalDeviceImageFormatInfo2 info = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_IMAGE_FORMAT_INFO_2, .pNext = kind ? &ext : NULL,
        .format = vk_find_format_entry(VKPI->hwfc->sw_format)->vkf, .type = VK_IMAGE_TYPE_2D, .tiling = VKPI_FC->tiling,
        .usage = VKPI_FC->usage, .flags = VK_IMAGE_CREATE_ALIAS_BIT,
    };
    VkExternalImageFormatProperties external = { .sType = VK_STRUCTURE_TYPE_EXTERNAL_IMAGE_FORMAT_PROPERTIES_KHR };
    VkImageFormatProperties2 props = { .sType = VK_STRUCTURE_TYPE_IMAGE_FORMAT_PROPERTIES_2, .pNext = &external };
    VkResult ret = VKPI_FN->GetPhysicalDeviceImageFormatProperties2(VKPI_HW->phys_dev, &info, &props);
    *success = ret == VK_SUCCESS;
    *compatible = external.externalMemoryProperties.compatibleHandleTypes;
    return true;
}
bool ff_vkhwp_planes(uint64_t s, uint64_t *count)
{
    *count = av_pix_fmt_count_planes(VKPI->hwfc->sw_format);
    return true;
}
bool ff_vkhwp_allocation_info(uint64_t s, uint64_t i, uint64_t exported)
{
    VKPI->allocations[i] = (VkExportMemoryAllocateInfo) {
        .sType = VK_STRUCTURE_TYPE_EXPORT_MEMORY_ALLOCATE_INFO, .pNext = VKPI_FC->alloc_pnext[i], .handleTypes = exported,
    };
    return true;
}
bool ff_vkhwp_pool_create(uint64_t s, uint64_t compatible, uint64_t *status)
{
    VkExternalMemoryImageCreateInfo ext = {
        .sType = VK_STRUCTURE_TYPE_EXTERNAL_MEMORY_IMAGE_CREATE_INFO, .pNext = VKPI_FC->create_pnext, .handleTypes = compatible,
    };
    *status = create_frame(VKPI->hwfc, &VKPI->frame, VKPI_FC->tiling, VKPI_FC->usage, VKPI_FC->img_flags,
                           VKPI_FC->nb_layers, compatible ? &ext : VKPI_FC->create_pnext);
    return true;
}
bool ff_vkhwp_pool_bind(uint64_t s, uint64_t *status)
{
    *status = alloc_bind_mem(VKPI->hwfc, VKPI->frame, VKPI->allocations, sizeof(*VKPI->allocations));
    return true;
}
bool ff_vkhwp_usage(uint64_t s, uint64_t *dpb, uint64_t *dst, uint64_t *encode, uint64_t *transfer)
{
    VkImageUsageFlags flags = VKPI_FC->usage;
    *dpb = !!(flags & VK_IMAGE_USAGE_VIDEO_DECODE_DPB_BIT_KHR);
    *dst = !!(flags & VK_IMAGE_USAGE_VIDEO_DECODE_DST_BIT_KHR);
    *encode = !!(flags & VK_IMAGE_USAGE_VIDEO_ENCODE_DPB_BIT_KHR);
    *transfer = !!(flags & VK_IMAGE_USAGE_TRANSFER_DST_BIT);
    return true;
}
bool ff_vkhwp_pool_prepare(uint64_t s, uint64_t mode, uint64_t *status)
{
    static const enum PrepMode modes[] = {
        PREP_MODE_GENERAL, PREP_MODE_WRITE, PREP_MODE_DECODING_DPB, PREP_MODE_DECODING_DST, PREP_MODE_ENCODING_DPB,
    };
    VulkanFramesPriv *fp = VKPI->hwfc->hwctx;
    *status = prepare_frame(VKPI->hwfc, &fp->compute_exec, VKPI->frame, modes[mode]);
    return true;
}
bool ff_vkhwp_wrap(uint64_t s, uint64_t *buf)
{
    *buf = (uintptr_t)av_buffer_create((uint8_t *)VKPI->frame, sizeof(AVVkFrame), vulkan_frame_free_cb, VKPI->hwfc, 0);
    return true;
}
static AVBufferRef *vulkan_pool_alloc(void *opaque, size_t size)
{
    FFVkPoolImage call = { .hwfc = opaque };
    uint64_t result;
    av_assert0(vive_vkhwp_pool((uintptr_t)&call, &result));
    return (AVBufferRef *)(uintptr_t)result;
}
#undef VKPI_FN
#undef VKPI_HW
#undef VKPI_DEV
#undef VKPI_FC
#undef VKPI
