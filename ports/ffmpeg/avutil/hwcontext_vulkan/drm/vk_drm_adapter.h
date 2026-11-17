/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vk_drm_api.h>

typedef struct FFVkDRMCall {
    AVHWFramesContext *hwfc;
    AVFrame *dst;
    const AVFrame *src;
    int flags;
    const AVDRMFrameDescriptor *input;
    AVDRMFrameDescriptor *output;
    AVVkFrame *frame;
    union {
        struct {
            VkSubresourceLayout layouts[AV_DRM_MAX_PLANES];
            VkMemoryFdPropertiesKHR fdprops;
            VkMemoryRequirements2 req;
            VkMemoryDedicatedRequirements ded;
            VkBindImageMemoryInfo binds[AV_DRM_MAX_PLANES];
            VkBindImagePlaneMemoryInfo planes[AV_DRM_MAX_PLANES];
        } in;
        struct {
            VkSemaphore sems[AV_DRM_MAX_PLANES];
            FFVkExecContext *exec;
        } sync;
        VkImageDrmFormatModifierPropertiesEXT modifier;
        AVFrame *tmp;
    };
} FFVkDRMCall;
#define D ((FFVkDRMCall *)(uintptr_t)s)
#define DRM_WORD(x) ((uint64_t)(uintptr_t)(x))
#define HW (D->hwfc)
#define DEV ((VulkanDevicePriv *)HW->device_ctx->hwctx)
#define CTX (&DEV->p)
#define VK (&DEV->vkctx.vkfn)
#define FRAMES ((VulkanFramesPriv *)HW->hwctx)
#define FRAME (D->frame)
#define IN (D->input)
#define OUT (D->output)

static int vulkan_map_from_drm_frame_sync(AVHWFramesContext *, AVFrame *, const AVDRMFrameDescriptor *, int);
static int vulkan_map_from_drm(AVHWFramesContext *, AVFrame *, const AVFrame *, int);
static int vulkan_map_to_drm(AVHWFramesContext *, AVFrame *, const AVFrame *, int);
static void vulkan_unmap_to_drm(AVHWFramesContext *, HWMapDescriptor *);

static bool ff_vkdrm_vkstatus(void *logctx, VkResult ret, const char *message, int error, uint64_t *status)
{
    if (ret != VK_SUCCESS)
        av_log(logctx, AV_LOG_ERROR, "%s: %s\n", message, ff_vk_ret2str(ret));
    *status = ret == VK_SUCCESS ? 0 : error;
    return true;
}

bool ff_vkdrm_counts(uint64_t s, uint64_t *layers, uint64_t *objects)
{
    *layers = IN->nb_layers;
    *objects = IN->nb_objects;
    return true;
}

bool ff_vkdrm_table(uint64_t *count)
{
    *count = FF_ARRAY_ELEMS(vulkan_drm_format_map);
    return true;
}

bool ff_vkdrm_row(uint64_t i, uint64_t *fourcc, uint64_t *vk)
{
    *fourcc = vulkan_drm_format_map[i].drm_fourcc;
    *vk = vulkan_drm_format_map[i].vk_format;
    return true;
}

bool ff_vkdrm_layer(uint64_t s, uint64_t i, uint64_t *fmt, uint64_t *planes)
{
    *fmt = IN->layers[i].format;
    *planes = IN->layers[i].nb_planes;
    return true;
}

bool ff_vkdrm_failure(uint64_t s, uint64_t kind, uint64_t i, uint64_t *status)
{
    switch (kind) {
    case 0:
        av_log(HW->device_ctx, AV_LOG_ERROR, "Unsupported DMABUF layer format %#08x!\n", IN->layers[i].format);
        *status = AVERROR(EINVAL);
        break;
    case 1:
        av_log(HW->device_ctx, AV_LOG_ERROR, "Unable to allocate memory for AVVkFrame!\n");
        *status = AVERROR(ENOMEM);
        break;
    case 2:
        *status = AVERROR(ENOMEM);
        break;
    case 3:
        av_log(HW, AV_LOG_ERROR, "Too many memory planes for DRM format!\n");
        *status = AVERROR_EXTERNAL;
        break;
    default:
        av_log(HW, AV_LOG_ERROR, "Cannot map to DRM layer, unsupported!\n");
        *status = AVERROR_PATCHWELCOME;
    }
    return true;
}

bool ff_vkdrm_frame_alloc(uint64_t s, uint64_t *ok)
{
    FRAME = av_vk_frame_alloc();
    *ok = !!FRAME;
    if (FRAME)
        FRAME->tiling = VK_IMAGE_TILING_DRM_FORMAT_MODIFIER_EXT;
    return true;
}

bool ff_vkdrm_map_flags(uint64_t s, uint64_t *read, uint64_t *write, uint64_t *queues)
{
    *read = !!(D->flags & AV_HWFRAME_MAP_READ);
    *write = !!(D->flags & AV_HWFRAME_MAP_WRITE);
    *queues = DEV->nb_img_qfs;
    return true;
}

bool ff_vkdrm_image_query(uint64_t s, uint64_t i, uint64_t fmt, uint64_t usage, uint64_t shared, uint64_t *status)
{
    VkPhysicalDeviceImageDrmFormatModifierInfoEXT drm = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_IMAGE_DRM_FORMAT_MODIFIER_INFO_EXT,
        .drmFormatModifier = IN->objects[0].format_modifier,
        .pQueueFamilyIndices = DEV->img_qfs, .queueFamilyIndexCount = DEV->nb_img_qfs,
        .sharingMode = shared ? VK_SHARING_MODE_CONCURRENT : VK_SHARING_MODE_EXCLUSIVE,
    };
    VkPhysicalDeviceExternalImageFormatInfo ext = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_EXTERNAL_IMAGE_FORMAT_INFO,
        .pNext = &drm, .handleType = VK_EXTERNAL_MEMORY_HANDLE_TYPE_DMA_BUF_BIT_EXT,
    };
    VkPhysicalDeviceImageFormatInfo2 info = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_IMAGE_FORMAT_INFO_2, .pNext = &ext,
        .format = fmt, .type = VK_IMAGE_TYPE_2D, .tiling = VK_IMAGE_TILING_DRM_FORMAT_MODIFIER_EXT, .usage = usage,
    };
    VkExternalImageFormatProperties ext_ret = { .sType = VK_STRUCTURE_TYPE_EXTERNAL_IMAGE_FORMAT_PROPERTIES_KHR };
    VkImageFormatProperties2 props = { .sType = VK_STRUCTURE_TYPE_IMAGE_FORMAT_PROPERTIES_2, .pNext = &ext_ret };
    VkResult ret = VK->GetPhysicalDeviceImageFormatProperties2(CTX->phys_dev, &info, &props);
    return ff_vkdrm_vkstatus(HW->device_ctx, ret, "Cannot map DRM frame to Vulkan", AVERROR_EXTERNAL, status);
}

bool ff_vkdrm_layout_in(uint64_t s, uint64_t i, uint64_t j)
{
    const AVDRMPlaneDescriptor *p = &IN->layers[i].planes[j];
    D->in.layouts[j] = (VkSubresourceLayout) { .offset = p->offset, .rowPitch = p->pitch };
    return true;
}

bool ff_vkdrm_image_create(uint64_t s, uint64_t i, uint64_t fmt, uint64_t usage,
                           uint64_t shared, uint64_t planes, uint64_t *status)
{
    VkImageDrmFormatModifierExplicitCreateInfoEXT drm = {
        .sType = VK_STRUCTURE_TYPE_IMAGE_DRM_FORMAT_MODIFIER_EXPLICIT_CREATE_INFO_EXT,
        .drmFormatModifier = IN->objects[0].format_modifier, .drmFormatModifierPlaneCount = planes,
        .pPlaneLayouts = D->in.layouts,
    };
    VkExternalMemoryImageCreateInfo ext = {
        .sType = VK_STRUCTURE_TYPE_EXTERNAL_MEMORY_IMAGE_CREATE_INFO, .pNext = &drm, .handleTypes = VK_EXTERNAL_MEMORY_HANDLE_TYPE_DMA_BUF_BIT_EXT,
    };
    VkImageCreateInfo info = {
        .sType = VK_STRUCTURE_TYPE_IMAGE_CREATE_INFO, .pNext = &ext, .imageType = VK_IMAGE_TYPE_2D,
        .format = fmt, .extent.depth = 1, .mipLevels = 1, .arrayLayers = 1,
        .tiling = VK_IMAGE_TILING_DRM_FORMAT_MODIFIER_EXT, .initialLayout = VK_IMAGE_LAYOUT_UNDEFINED,
        .usage = usage, .samples = VK_SAMPLE_COUNT_1_BIT,
        .pQueueFamilyIndices = DEV->img_qfs, .queueFamilyIndexCount = DEV->nb_img_qfs,
        .sharingMode = shared ? VK_SHARING_MODE_CONCURRENT : VK_SHARING_MODE_EXCLUSIVE,
    };
    get_plane_wh(&info.extent.width, &info.extent.height, HW->sw_format, D->src->width, D->src->height, i);
    VkResult ret = VK->CreateImage(CTX->act_dev, &info, CTX->alloc, &FRAME->img[i]);
    return ff_vkdrm_vkstatus(HW->device_ctx, ret, "Image creation failure", AVERROR(EINVAL), status);
}

bool ff_vkdrm_sem_timeline(uint64_t s, uint64_t i, uint64_t *status)
{
    VkSemaphoreTypeCreateInfo type = { .sType = VK_STRUCTURE_TYPE_SEMAPHORE_TYPE_CREATE_INFO, .semaphoreType = VK_SEMAPHORE_TYPE_TIMELINE };
    VkSemaphoreCreateInfo info = { .sType = VK_STRUCTURE_TYPE_SEMAPHORE_CREATE_INFO, .pNext = &type };
    VkResult ret = VK->CreateSemaphore(CTX->act_dev, &info, CTX->alloc, &FRAME->sem[i]);
    return ff_vkdrm_vkstatus(CTX, ret, "Failed to create semaphore", AVERROR_EXTERNAL, status);
}

bool ff_vkdrm_image_state(uint64_t s, uint64_t i)
{
    FRAME->queue_family[i] = VK_QUEUE_FAMILY_EXTERNAL;
    FRAME->layout[i] = VK_IMAGE_LAYOUT_UNDEFINED;
    FRAME->access[i] = 0;
    FRAME->sem_value[i] = 0;
    return true;
}

bool ff_vkdrm_dup_object(uint64_t s, uint64_t i, uint64_t *fd)
{
    *fd = dup(IN->objects[IN->layers[i].planes[0].object_index].fd);
    return true;
}

bool ff_vkdrm_fd_properties(uint64_t s, uint64_t fd, uint64_t *status)
{
    D->in.fdprops = (VkMemoryFdPropertiesKHR) { .sType = VK_STRUCTURE_TYPE_MEMORY_FD_PROPERTIES_KHR };
    VkResult ret = VK->GetMemoryFdPropertiesKHR(CTX->act_dev, VK_EXTERNAL_MEMORY_HANDLE_TYPE_DMA_BUF_BIT_EXT, (int)fd, &D->in.fdprops);
    return ff_vkdrm_vkstatus(HW, ret, "Failed to get FD properties", AVERROR_EXTERNAL, status);
}

bool ff_vkdrm_requirements(uint64_t s, uint64_t i, uint64_t *prefers, uint64_t *requires)
{
    VkImageMemoryRequirementsInfo2 info = { .sType = VK_STRUCTURE_TYPE_IMAGE_MEMORY_REQUIREMENTS_INFO_2, .image = FRAME->img[i] };
    D->in.ded = (VkMemoryDedicatedRequirements) { .sType = VK_STRUCTURE_TYPE_MEMORY_DEDICATED_REQUIREMENTS };
    D->in.req = (VkMemoryRequirements2) { .sType = VK_STRUCTURE_TYPE_MEMORY_REQUIREMENTS_2, .pNext = &D->in.ded };
    VK->GetImageMemoryRequirements2(CTX->act_dev, &info, &D->in.req);
    *prefers = D->in.ded.prefersDedicatedAllocation;
    *requires = D->in.ded.requiresDedicatedAllocation;
    return true;
}

bool ff_vkdrm_allocate(uint64_t s, uint64_t i, uint64_t fd, uint64_t dedicated, uint64_t *status)
{
    VkImportMemoryFdInfoKHR import = { .sType = VK_STRUCTURE_TYPE_IMPORT_MEMORY_FD_INFO_KHR, .fd = (int)fd,
                                       .handleType = VK_EXTERNAL_MEMORY_HANDLE_TYPE_DMA_BUF_BIT_EXT };
    VkMemoryDedicatedAllocateInfo ded = { .sType = VK_STRUCTURE_TYPE_MEMORY_DEDICATED_ALLOCATE_INFO, .pNext = &import, .image = FRAME->img[i] };
    D->in.req.memoryRequirements.memoryTypeBits = D->in.fdprops.memoryTypeBits;
    *status = alloc_mem(HW->device_ctx, &D->in.req.memoryRequirements, VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT,
                        dedicated ? (void *)&ded : (void *)&import, &FRAME->flags, &FRAME->mem[i]);
    return true;
}

bool ff_vkdrm_mem_size(uint64_t s, uint64_t i)
{
    FRAME->size[i] = D->in.req.memoryRequirements.size;
    return true;
}

bool ff_vkdrm_close_fd(uint64_t fd)
{
    close((int)fd);
    return true;
}

static const VkImageAspectFlagBits ff_vkdrm_aspects[] = {
    VK_IMAGE_ASPECT_MEMORY_PLANE_0_BIT_EXT, VK_IMAGE_ASPECT_MEMORY_PLANE_1_BIT_EXT,
    VK_IMAGE_ASPECT_MEMORY_PLANE_2_BIT_EXT, VK_IMAGE_ASPECT_MEMORY_PLANE_3_BIT_EXT,
};

bool ff_vkdrm_binding(uint64_t s, uint64_t n, uint64_t i, uint64_t aspect, uint64_t multi)
{
    D->in.planes[n] = (VkBindImagePlaneMemoryInfo) { .sType = VK_STRUCTURE_TYPE_BIND_IMAGE_PLANE_MEMORY_INFO, .planeAspect = ff_vkdrm_aspects[aspect] };
    D->in.binds[n] = (VkBindImageMemoryInfo) { .sType = VK_STRUCTURE_TYPE_BIND_IMAGE_MEMORY_INFO,
        .pNext = multi ? &D->in.planes[n] : NULL, .image = FRAME->img[i], .memory = FRAME->mem[i] };
    return true;
}

bool ff_vkdrm_bind_images(uint64_t s, uint64_t count, uint64_t *status)
{
    VkResult ret = VK->BindImageMemory2(CTX->act_dev, count, D->in.binds);
    return ff_vkdrm_vkstatus(HW->device_ctx, ret, "Failed to bind memory", AVERROR_EXTERNAL, status);
}

bool ff_vkdrm_free_frame(uint64_t s)
{
    vulkan_frame_free(HW, FRAME);
    return true;
}

bool ff_vkdrm_import_mapped(uint64_t s)
{
    D->dst->data[0] = (uint8_t *)FRAME;
    D->dst->width = D->src->width;
    D->dst->height = D->src->height;
    return true;
}

bool ff_vkdrm_create_map(uint64_t s, uint64_t exporting, uint64_t *status)
{
    if (exporting)
        *status = ff_hwframe_map_create(D->src->hw_frames_ctx, D->dst, D->src, vulkan_unmap_to_drm, OUT);
    else
        *status = ff_hwframe_map_create(D->dst->hw_frames_ctx, D->dst, D->src, vulkan_unmap_from_drm, FRAME);
    return true;
}

bool ff_vkdrm_abort_map(uint64_t s)
{
    vulkan_frame_free(HW->device_ctx->hwctx, FRAME);
    D->dst->data[0] = NULL;
    return true;
}

bool ff_vkdrm_imported_sync(uint64_t s, uint64_t *status)
{
    *status = vulkan_map_from_drm_frame_sync(HW, D->dst, IN, D->flags);
    return true;
}

bool ff_vkdrm_mapped(uint64_t s, uint64_t exporting)
{
    if (exporting)
        av_log(HW, AV_LOG_VERBOSE, "Mapped AVVkFrame to a DRM object!\n");
    else
        av_log(HW, AV_LOG_DEBUG, "Mapped DRM object to Vulkan!\n");
    return true;
}

bool ff_vkdrm_sync_info(uint64_t s, uint64_t *supported, uint64_t *count)
{
#ifdef DMA_BUF_IOCTL_EXPORT_SYNC_FILE
    *supported = !!(DEV->vkctx.extensions & FF_VK_EXT_EXTERNAL_FD_SEM);
#else
    *supported = 0;
#endif
    *count = IN->nb_objects;
    return true;
}

bool ff_vkdrm_implicit_fd(uint64_t s, uint64_t i, uint64_t *status, uint64_t *fd)
{
#ifdef DMA_BUF_IOCTL_EXPORT_SYNC_FILE
    struct dma_buf_export_sync_file info = { .flags = DMA_BUF_SYNC_READ, .fd = -1 };
    int err = ioctl(IN->objects[i].fd, DMA_BUF_IOCTL_EXPORT_SYNC_FILE, &info);
    if (err) {
        err = AVERROR(errno);
        av_log(CTX, AV_LOG_ERROR, "Failed to retrieve implicit DRM sync file: %s\n", av_err2str(err));
    }
    *status = err;
    *fd = info.fd;
#else
    *status = AVERROR(ENOSYS);
    *fd = -1;
#endif
    return true;
}

bool ff_vkdrm_binary_sem(uint64_t s, uint64_t i, uint64_t *status)
{
    VkSemaphoreTypeCreateInfo type = { .sType = VK_STRUCTURE_TYPE_SEMAPHORE_TYPE_CREATE_INFO, .semaphoreType = VK_SEMAPHORE_TYPE_BINARY };
    VkSemaphoreCreateInfo info = { .sType = VK_STRUCTURE_TYPE_SEMAPHORE_CREATE_INFO, .pNext = &type };
    VkResult ret = VK->CreateSemaphore(CTX->act_dev, &info, CTX->alloc, &D->sync.sems[i]);
    return ff_vkdrm_vkstatus(CTX, ret, "Failed to create semaphore", AVERROR_EXTERNAL, status);
}

bool ff_vkdrm_import_sem(uint64_t s, uint64_t i, uint64_t fd, uint64_t *status)
{
    VkImportSemaphoreFdInfoKHR info = {
        .sType = VK_STRUCTURE_TYPE_IMPORT_SEMAPHORE_FD_INFO_KHR,
        .handleType = VK_EXTERNAL_SEMAPHORE_HANDLE_TYPE_SYNC_FD_BIT, .flags = VK_SEMAPHORE_IMPORT_TEMPORARY_BIT,
        .semaphore = D->sync.sems[i], .fd = (int)fd,
    };
    VkResult ret = VK->ImportSemaphoreFdKHR(CTX->act_dev, &info);
    return ff_vkdrm_vkstatus(CTX, ret, "Failed to import semaphore", AVERROR_EXTERNAL, status);
}

bool ff_vkdrm_destroy_sem(uint64_t s, uint64_t i)
{
    VK->DestroySemaphore(CTX->act_dev, D->sync.sems[i], CTX->alloc);
    return true;
}

bool ff_vkdrm_exec_start(uint64_t s)
{
    D->sync.exec = ff_vk_exec_get(&DEV->vkctx, &FRAMES->compute_exec);
    ff_vk_exec_start(&DEV->vkctx, D->sync.exec);
    return true;
}

bool ff_vkdrm_exec_sems(uint64_t s, uint64_t count, uint64_t *status)
{
    *status = ff_vk_exec_add_dep_bool_sem(&DEV->vkctx, D->sync.exec, D->sync.sems, count,
                                          VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT, 1);
    return true;
}

bool ff_vkdrm_exec_frame(uint64_t s, uint64_t *status)
{
    *status = ff_vk_exec_add_dep_frame(&DEV->vkctx, D->sync.exec, D->dst,
                                       VK_PIPELINE_STAGE_2_NONE, VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT);
    return true;
}

bool ff_vkdrm_barrier(uint64_t s, uint64_t read, uint64_t write, uint64_t shared)
{
    VkImageMemoryBarrier2 barriers[AV_NUM_DATA_POINTERS];
    int count = 0;
    ff_vk_frame_barrier(&DEV->vkctx, D->sync.exec, D->dst, barriers, &count,
                        VK_PIPELINE_STAGE_2_NONE, VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT,
                        (read ? VK_ACCESS_2_SHADER_SAMPLED_READ_BIT : 0) | (write ? VK_ACCESS_2_SHADER_STORAGE_WRITE_BIT : 0),
                        VK_IMAGE_LAYOUT_GENERAL, shared ? VK_QUEUE_FAMILY_IGNORED : DEV->img_qfs[0]);
    VkDependencyInfo dep = {
        .sType = VK_STRUCTURE_TYPE_DEPENDENCY_INFO, .pImageMemoryBarriers = barriers, .imageMemoryBarrierCount = count,
    };
    VK->CmdPipelineBarrier2(D->sync.exec->buf, &dep);
    return true;
}

bool ff_vkdrm_submit(uint64_t s, uint64_t *status)
{
    *status = ff_vk_exec_submit(&DEV->vkctx, D->sync.exec);
    return true;
}

bool ff_vkdrm_prepare_import(uint64_t s, uint64_t *status)
{
    av_log(CTX, AV_LOG_WARNING, "No support for synchronization when importing DMA-BUFs, image may be corrupted.\n");
    *status = prepare_frame(HW, &FRAMES->compute_exec, (AVVkFrame *)D->dst->data[0], PREP_MODE_EXTERNAL_IMPORT);
    return true;
}

bool ff_vkdrm_desc_alloc(uint64_t s, uint64_t *ok)
{
    OUT = av_mallocz(sizeof(*OUT));
    *ok = !!OUT;
    return true;
}

bool ff_vkdrm_prepare_export(uint64_t s, uint64_t *status)
{
    *status = prepare_frame(HW, &FRAMES->compute_exec, FRAME, PREP_MODE_EXTERNAL_EXPORT);
    return true;
}

bool ff_vkdrm_wait_timelines(uint64_t s, uint64_t count)
{
    VkSemaphoreWaitInfo wait = { .sType = VK_STRUCTURE_TYPE_SEMAPHORE_WAIT_INFO, .semaphoreCount = count,
                                 .pSemaphores = FRAME->sem, .pValues = FRAME->sem_value };
    VK->WaitSemaphores(CTX->act_dev, &wait, UINT64_MAX);
    return true;
}

bool ff_vkdrm_modifier(uint64_t s, uint64_t *status)
{
    D->modifier = (VkImageDrmFormatModifierPropertiesEXT) { .sType = VK_STRUCTURE_TYPE_IMAGE_DRM_FORMAT_MODIFIER_PROPERTIES_EXT };
    VkResult ret = VK->GetImageDrmFormatModifierPropertiesEXT(CTX->act_dev, FRAME->img[0], &D->modifier);
    if (ret != VK_SUCCESS)
        av_log(HW, AV_LOG_ERROR, "Failed to retrieve DRM format modifier!\n");
    *status = ret == VK_SUCCESS ? 0 : AVERROR_EXTERNAL;
    return true;
}

bool ff_vkdrm_image_count(uint64_t s, uint64_t *count)
{
    *count = ff_vk_count_images(FRAME);
    return true;
}

bool ff_vkdrm_has_memory(uint64_t s, uint64_t i, uint64_t *yes)
{
    *yes = !!FRAME->mem[i];
    return true;
}

bool ff_vkdrm_export_fd(uint64_t s, uint64_t i, uint64_t *status)
{
    VkMemoryGetFdInfoKHR info = { .sType = VK_STRUCTURE_TYPE_MEMORY_GET_FD_INFO_KHR, .memory = FRAME->mem[i],
                                  .handleType = VK_EXTERNAL_MEMORY_HANDLE_TYPE_DMA_BUF_BIT_EXT };
    VkResult ret = VK->GetMemoryFdKHR(CTX->act_dev, &info, &OUT->objects[i].fd);
    if (ret != VK_SUCCESS)
        av_log(HW, AV_LOG_ERROR, "Unable to export the image as a FD!\n");
    *status = ret == VK_SUCCESS ? 0 : AVERROR_EXTERNAL;
    return true;
}

bool ff_vkdrm_object_out(uint64_t s, uint64_t i)
{
    OUT->nb_objects++;
    OUT->objects[i].size = FRAME->size[i];
    OUT->objects[i].format_modifier = D->modifier.drmFormatModifier;
    return true;
}

bool ff_vkdrm_set_layers(uint64_t s, uint64_t count)
{
    OUT->nb_layers = count;
    return true;
}

bool ff_vkdrm_layer_out_info(uint64_t s, uint64_t i, uint64_t *vk, uint64_t *planes)
{
    *vk = av_vkfmt_from_pixfmt(HW->sw_format)[i];
    *planes = FRAMES->drm_format_modifier_properties[i].drmFormatModifierPlaneCount;
    return true;
}

bool ff_vkdrm_set_layer(uint64_t s, uint64_t i, uint64_t fmt, uint64_t planes)
{
    OUT->layers[i].format = fmt;
    OUT->layers[i].nb_planes = planes;
    return true;
}

bool ff_vkdrm_plane_out(uint64_t s, uint64_t i, uint64_t j, uint64_t object)
{
    VkImageSubresource sub = { .aspectMask = ff_vkdrm_aspects[j] };
    VkSubresourceLayout layout;
    OUT->layers[i].planes[j].object_index = (int)object;
    VK->GetImageSubresourceLayout(CTX->act_dev, FRAME->img[i], &sub, &layout);
    OUT->layers[i].planes[j].offset = layout.offset;
    OUT->layers[i].planes[j].pitch = layout.rowPitch;
    return true;
}

bool ff_vkdrm_export_mapped(uint64_t s)
{
    D->dst->width = D->src->width;
    D->dst->height = D->src->height;
    D->dst->data[0] = (uint8_t *)OUT;
    return true;
}

bool ff_vkdrm_desc_free(uint64_t s)
{
    av_free(OUT);
    return true;
}

bool ff_vkdrm_resync(uint64_t s)
{
    vulkan_map_from_drm_frame_sync(HW, D->dst, IN, AV_HWFRAME_MAP_READ | AV_HWFRAME_MAP_WRITE);
    return true;
}

bool ff_vkdrm_object_fd(uint64_t s, uint64_t i, uint64_t *fd)
{
    *fd = IN->objects[i].fd;
    return true;
}

#if CONFIG_VAAPI
bool ff_vkdrm_temp_alloc(uint64_t s, uint64_t *ok)
{
    D->tmp = av_frame_alloc();
    *ok = !!D->tmp;
    return true;
}

bool ff_vkdrm_temp_format(uint64_t s)
{
    D->tmp->format = AV_PIX_FMT_DRM_PRIME;
    return true;
}

bool ff_vkdrm_va_wait(uint64_t s)
{
    AVHWFramesContext *fc = (AVHWFramesContext *)D->src->hw_frames_ctx->data;
    AVVAAPIDeviceContext *ctx = fc->device_ctx->hwctx;
    vaSyncSurface(ctx->display, (VASurfaceID)(uintptr_t)D->src->data[3]);
    return true;
}

bool ff_vkdrm_map_temp(uint64_t s, uint64_t exporting, uint64_t *status)
{
    *status = exporting ? av_hwframe_map(D->dst, D->tmp, D->flags) : av_hwframe_map(D->tmp, D->src, D->flags);
    return true;
}

bool ff_vkdrm_map_external(uint64_t s, uint64_t exporting, uint64_t *status)
{
    *status = exporting ? vulkan_map_to_drm(HW, D->tmp, D->src, D->flags) : vulkan_map_from_drm(HW, D->dst, D->tmp, D->flags);
    return true;
}

bool ff_vkdrm_replace(uint64_t s, uint64_t *status)
{
    *status = ff_hwframe_map_replace(D->dst, D->src);
    return true;
}

bool ff_vkdrm_temp_free(uint64_t s)
{
    av_frame_free(&D->tmp);
    return true;
}
#endif

static int vulkan_map_from_drm_frame_sync(AVHWFramesContext *hwfc, AVFrame *dst, const AVDRMFrameDescriptor *desc, int flags)
{
    FFVkDRMCall call = { .hwfc = hwfc, .dst = dst, .input = desc, .flags = flags };
    uint64_t status;
    av_assert0(vive_vkdrm_sync_frame(DRM_WORD(&call), &status));
    return (int)status;
}

static int vulkan_map_from_drm(AVHWFramesContext *hwfc, AVFrame *dst, const AVFrame *src, int flags)
{
    FFVkDRMCall call = { .hwfc = hwfc, .dst = dst, .src = src, .flags = flags, .input = (AVDRMFrameDescriptor *)src->data[0] };
    uint64_t status;
    av_assert0(vive_vkdrm_import_frame(DRM_WORD(&call), &status));
    return (int)status;
}

static void vulkan_unmap_to_drm(AVHWFramesContext *hwfc, HWMapDescriptor *map)
{
    FFVkDRMCall call = { .hwfc = hwfc, .dst = map->source, .input = map->priv, .output = map->priv };
    av_assert0(vive_vkdrm_unmap(DRM_WORD(&call)));
}

static int vulkan_map_to_drm(AVHWFramesContext *hwfc, AVFrame *dst, const AVFrame *src, int flags)
{
    FFVkDRMCall call = { .hwfc = hwfc, .dst = dst, .src = src, .flags = flags, .frame = (AVVkFrame *)src->data[0] };
    uint64_t status;
    av_assert0(vive_vkdrm_export_frame(DRM_WORD(&call), &status));
    return (int)status;
}

#if CONFIG_VAAPI
static int vulkan_map_from_vaapi(AVHWFramesContext *hwfc, AVFrame *dst, const AVFrame *src, int flags)
{
    FFVkDRMCall call = { .hwfc = hwfc, .dst = dst, .src = src, .flags = flags };
    uint64_t status;
    av_assert0(vive_vkdrm_vaapi(DRM_WORD(&call), 0, &status));
    return (int)status;
}

static int vulkan_map_to_vaapi(AVHWFramesContext *hwfc, AVFrame *dst, const AVFrame *src, int flags)
{
    FFVkDRMCall call = { .hwfc = hwfc, .dst = dst, .src = src, .flags = flags };
    uint64_t status;
    av_assert0(vive_vkdrm_vaapi(DRM_WORD(&call), 1, &status));
    return (int)status;
}
#endif
#undef DRM_WORD
#undef D
#undef HW
#undef DEV
#undef CTX
#undef VK
#undef FRAMES
#undef FRAME
#undef IN
#undef OUT
