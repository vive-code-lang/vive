/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* The SDK function table records parameters at the FFmpeg-to-driver boundary. */
#include <stdio.h>
#include <inttypes.h>
#include "trace_provider.c"

#define HANDLE(type, n) ((type)(uintptr_t)(n))

static VkResult VKAPI_CALL image_properties(VkPhysicalDevice d, const VkPhysicalDeviceImageFormatInfo2 *in,
                                             VkImageFormatProperties2 *out)
{
    const VkPhysicalDeviceExternalImageFormatInfo *ext = in->pNext;
    const VkPhysicalDeviceImageDrmFormatModifierInfoEXT *mod = ext->pNext;
    int fail = event("format-properties");
    printf("(%u,%u,%u,%u,%u,%u,%"PRIu64",%u,%u)", in->format, in->type, in->tiling, in->usage,
           in->flags, ext->handleType, mod->drmFormatModifier, mod->sharingMode, mod->queueFamilyIndexCount);
    return fail ? VK_ERROR_FORMAT_NOT_SUPPORTED : VK_SUCCESS;
}
static VkResult VKAPI_CALL image_create(VkDevice d, const VkImageCreateInfo *c,
                                        const VkAllocationCallbacks *a, VkImage *image)
{
    const VkExternalMemoryImageCreateInfo *ext = c->pNext;
    const VkImageDrmFormatModifierExplicitCreateInfoEXT *mod = ext->pNext;
    int fail = event("create-image");
    printf("(%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%"PRIu64"", c->format, c->extent.width, c->extent.height,
           c->extent.depth, c->usage, c->flags, c->initialLayout, c->samples, c->sharingMode,
           c->queueFamilyIndexCount, mod->drmFormatModifierPlaneCount, mod->drmFormatModifier);
    for (unsigned i = 0; i < c->queueFamilyIndexCount; i++) printf(",q%u", c->pQueueFamilyIndices[i]);
    for (unsigned i = 0; i < mod->drmFormatModifierPlaneCount; i++) {
        const VkSubresourceLayout *p = &mod->pPlaneLayouts[i];
        printf(",p%"PRIu64"/%"PRIu64"/%"PRIu64"/%"PRIu64"/%"PRIu64,
               p->offset, p->rowPitch, p->size, p->arrayPitch, p->depthPitch);
    }
    printf(")");
    if (fail) return VK_ERROR_INITIALIZATION_FAILED;
    *image = HANDLE(VkImage, 300 + ++trace_images);
    return VK_SUCCESS;
}
static VkResult VKAPI_CALL sem_create(VkDevice d, const VkSemaphoreCreateInfo *in,
                                      const VkAllocationCallbacks *a, VkSemaphore *out)
{
    const VkSemaphoreTypeCreateInfo *type = in->pNext;
    int fail = event(type->semaphoreType == VK_SEMAPHORE_TYPE_BINARY ? "binary-sem" : "timeline-sem");
    printf("(%u,%"PRIu64")", type->semaphoreType, type->initialValue);
    if (fail) return VK_ERROR_OUT_OF_DEVICE_MEMORY;
    *out = HANDLE(VkSemaphore, 400 + ++trace_sems);
    return VK_SUCCESS;
}
static void VKAPI_CALL sem_destroy(VkDevice d, VkSemaphore sem, const VkAllocationCallbacks *a)
{
    event("destroy-sem");
    printf("(%zu)", (size_t)sem);
}
static VkResult VKAPI_CALL fd_properties(VkDevice d, VkExternalMemoryHandleTypeFlagBits type,
                                         int fd, VkMemoryFdPropertiesKHR *out)
{
    int fail = event("fd-properties");
    printf("(%u,%d)", type, fd);
    out->memoryTypeBits = 1u << (fd & 3);
    return fail ? VK_ERROR_INVALID_EXTERNAL_HANDLE : VK_SUCCESS;
}
static void VKAPI_CALL memory_requirements(VkDevice d, const VkImageMemoryRequirementsInfo2 *in, VkMemoryRequirements2 *out)
{
    VkMemoryDedicatedRequirements *ded = out->pNext;
    event("memory-requirements");
    printf("(%zu)", (size_t)in->image);
    out->memoryRequirements = (VkMemoryRequirements){ .size = 65536 + (size_t)in->image, .alignment = 256, .memoryTypeBits = 0xff };
    ded->prefersDedicatedAllocation = (size_t)in->image & 1;
}
static VkResult VKAPI_CALL bind_images(VkDevice d, uint32_t n, const VkBindImageMemoryInfo *b)
{
    int fail = event("bind-images");
    printf("(%u", n);
    for (unsigned i = 0; i < n; i++) {
        const VkBindImagePlaneMemoryInfo *plane = b[i].pNext;
        printf(",%zu/%zu/%"PRIu64"/%u", (size_t)b[i].image, (size_t)b[i].memory,
               b[i].memoryOffset, plane ? plane->planeAspect : 0);
    }
    printf(")");
    return fail ? VK_ERROR_OUT_OF_DEVICE_MEMORY : VK_SUCCESS;
}
static VkResult VKAPI_CALL import_sem(VkDevice d, const VkImportSemaphoreFdInfoKHR *i)
{
    int fail = event("import-sem");
    printf("(%zu,%u,%u,%d)", (size_t)i->semaphore, i->handleType, i->flags, i->fd);
    return fail ? VK_ERROR_INVALID_EXTERNAL_HANDLE : VK_SUCCESS;
}
static void VKAPI_CALL pipeline_barrier(VkCommandBuffer cmd, const VkDependencyInfo *info)
{
    event("pipeline-barrier");
    printf("(%zu,%u,%u)", (size_t)cmd, info->imageMemoryBarrierCount, info->pImageMemoryBarriers[0].dstQueueFamilyIndex);
}
static VkResult VKAPI_CALL wait_sems(VkDevice d, const VkSemaphoreWaitInfo *i, uint64_t timeout)
{
    int fail = event("wait-sems");
    printf("(%"PRIu64",%u,%u", timeout, i->flags, i->semaphoreCount);
    for (unsigned j = 0; j < i->semaphoreCount; j++) printf(",%zu/%"PRIu64, (size_t)i->pSemaphores[j], i->pValues[j]);
    printf(")");
    return fail ? VK_TIMEOUT : VK_SUCCESS;
}
static VkResult VKAPI_CALL get_modifier(VkDevice d, VkImage image, VkImageDrmFormatModifierPropertiesEXT *out)
{
    int fail = event("get-modifier");
    printf("(%zu)", (size_t)image);
    out->drmFormatModifier = 0xabcdef0123456789ULL;
    return fail ? VK_ERROR_FORMAT_NOT_SUPPORTED : VK_SUCCESS;
}
static VkResult VKAPI_CALL export_fd(VkDevice d, const VkMemoryGetFdInfoKHR *i, int *fd)
{
    int fail = event("export-fd");
    printf("(%zu,%u)", (size_t)i->memory, i->handleType);
    *fd = (size_t)i->memory - 400;
    return fail ? VK_ERROR_TOO_MANY_OBJECTS : VK_SUCCESS;
}
static void VKAPI_CALL subresource(VkDevice d, VkImage image, const VkImageSubresource *s, VkSubresourceLayout *out)
{
    event("subresource");
    printf("(%zu,%u,%u,%u)", (size_t)image, s->aspectMask, s->mipLevel, s->arrayLayer);
    *out = (VkSubresourceLayout){ .offset = (size_t)image * 4096 + s->aspectMask, .rowPitch = 0x100000012ULL + s->aspectMask };
}

static void show_descriptor(const AVDRMFrameDescriptor *d)
{
    printf(" descriptor(%d,%d)", d->nb_objects, d->nb_layers);
    for (int i = 0; i < d->nb_objects; i++)
        printf(" obj(%d,%zu,%"PRIu64")", d->objects[i].fd, d->objects[i].size, d->objects[i].format_modifier);
    for (int i = 0; i < d->nb_layers; i++) {
        const AVDRMLayerDescriptor *l = &d->layers[i];
        printf(" layer(%u,%d", l->format, l->nb_planes);
        for (int j = 0; j < l->nb_planes; j++)
            printf(",%d/%td/%td", l->planes[j].object_index, l->planes[j].offset, l->planes[j].pitch);
        printf(")");
    }
}
static void show_vk(const AVVkFrame *f)
{
    printf(" vkframe(%u,%u)", f->tiling, f->flags);
    for (int i = 0; i < 2; i++)
        printf(" img(%zu,%zu,%zu,%zu,%u,%u,%u,%"PRIu64")", (size_t)f->img[i], (size_t)f->mem[i],
               (size_t)f->sem[i], f->size[i], f->queue_family[i], f->layout[i], f->access[i], f->sem_value[i]);
}

/* Vary independent choices orthogonally to keep failed traces attributable to one operation. */
enum Route { IMPORT, EXPORT, VA_IMPORT, VA_EXPORT };
enum Mode { NORMAL, FALLBACK, ONE_QUEUE, ONE_OBJECT, LARGE_PLANES, BAD_FORMAT, FOUR_INPUT_PLANES, NO_MODIFIER };
static int cases;
static uint32_t input_format = DRM_FORMAT_R8;

static int check(enum Route route, enum Mode mode, int flags, const char *failure, int nth, int expect_error)
{
    VulkanDevicePriv p = { 0 };
    VulkanFramesPriv fp = { 0 };
    AVHWDeviceContext device = { .hwctx = &p };
    AVHWFramesContext fc = { .device_ctx = &device, .hwctx = &fp, .sw_format = AV_PIX_FMT_NV12 };
    AVVAAPIDeviceContext va_device = { .display = HANDLE(VADisplay, 41) };
    AVHWDeviceContext vadev = { .hwctx = &va_device };
    AVHWFramesContext vafc = { .device_ctx = &vadev };
    AVBufferRef varef = { .data = (uint8_t *)&vafc };
    AVVkFrame original = { 0 };
    AVFrame src = { .width = 63, .height = 35 };
    AVFrame dst = { 0 };
    VkDrmFormatModifierPropertiesEXT props[2] = {
        { .drmFormatModifierPlaneCount = mode == LARGE_PLANES ? 5 : 4 },
        { .drmFormatModifierPlaneCount = 1 },
    };
    int exporting = route == EXPORT || route == VA_EXPORT;
    int ret;
    trace_frames = &fc;
    trace_exec.buf = HANDLE(VkCommandBuffer, 71);
    trace_fail = failure;
    trace_nth = nth;
    trace_calls = trace_seen = trace_images = trace_sems = trace_memory = 0;
    trace_map = (HWMapDescriptor){ 0 };
    trace_tmp = (AVFrame){ 0 };
    trace_vkframe = (AVVkFrame){ 0 };
    trace_descriptor = (AVDRMFrameDescriptor){ 0 };
    trace_input = (AVDRMFrameDescriptor){ .nb_objects = 2, .nb_layers = 2 };
    trace_input.objects[0] = (AVDRMObjectDescriptor){ .fd = 11, .size = 9000, .format_modifier = 0x1020304050607080ULL };
    trace_input.objects[1] = (AVDRMObjectDescriptor){ .fd = 16, .size = 6000, .format_modifier = 0x60 };
    trace_input.layers[0] = (AVDRMLayerDescriptor){ .format = DRM_FORMAT_R8, .nb_planes = 3,
        .planes = { { .object_index=1, .offset=4, .pitch=75 }, { .object_index=1, .offset=101, .pitch=33 },
                    { .object_index=1, .offset=190, .pitch=22 } } };
    trace_input.layers[1] = (AVDRMLayerDescriptor){ .format = mode == BAD_FORMAT ? 0xfedcba98 : DRM_FORMAT_RG88, .nb_planes = 1,
        .planes = { { .object_index=0, .offset=234, .pitch=43 } } };
    trace_input.layers[0].format = input_format;
    if (mode == ONE_OBJECT) {
        trace_input.nb_objects = 1;
        for (int i = 0; i < trace_input.layers[0].nb_planes; i++)
            trace_input.layers[0].planes[i].object_index = 0;
    }
    if (mode == FOUR_INPUT_PLANES) {
        trace_input.nb_layers = 1;
        trace_input.layers[0].nb_planes = 4;
        trace_input.layers[0].planes[3] = (AVDRMPlaneDescriptor){ .object_index=1, .offset=300, .pitch=15 };
    }
    if (exporting && mode == BAD_FORMAT) fc.sw_format = AV_PIX_FMT_GRAYF32;
    fp.drm_format_modifier_properties[0] = props[0];
    fp.drm_format_modifier_properties[1] = props[1];
    p.nb_img_qfs = mode == ONE_QUEUE ? 1 : 2;
    p.img_qfs[0] = 2; p.img_qfs[1] = 5;
    if (mode != FALLBACK) p.vkctx.extensions |= FF_VK_EXT_EXTERNAL_FD_SEM;
    if (mode != NO_MODIFIER) p.vkctx.extensions |= FF_VK_EXT_DRM_MODIFIER_FLAGS;
    p.vkctx.vkfn = (FFVulkanFunctions){
        .GetPhysicalDeviceImageFormatProperties2 = image_properties, .CreateImage = image_create,
        .CreateSemaphore = sem_create, .DestroySemaphore = sem_destroy, .GetMemoryFdPropertiesKHR = fd_properties,
        .GetImageMemoryRequirements2 = memory_requirements, .BindImageMemory2 = bind_images, .ImportSemaphoreFdKHR = import_sem,
        .CmdPipelineBarrier2 = pipeline_barrier, .WaitSemaphores = wait_sems, .GetMemoryFdKHR = export_fd,
        .GetImageDrmFormatModifierPropertiesEXT = get_modifier, .GetImageSubresourceLayout = subresource,
    };
    for (int i = 0; i < 2; i++) {
        original.img[i] = HANDLE(VkImage, 301 + i);
        original.mem[i] = (i && mode == ONE_OBJECT) ? NULL : HANDLE(VkDeviceMemory, 501 + i);
        original.sem[i] = HANDLE(VkSemaphore, 401 + i);
        original.sem_value[i] = UINT64_C(0x1000000ee) + i;
        original.size[i] = 65537 + i;
    }
    src.format = exporting ? AV_PIX_FMT_VULKAN : route == VA_IMPORT ? AV_PIX_FMT_VAAPI : AV_PIX_FMT_DRM_PRIME;
    dst.format = exporting ? route == VA_EXPORT ? AV_PIX_FMT_VAAPI : AV_PIX_FMT_DRM_PRIME : AV_PIX_FMT_VULKAN;
    src.data[0] = exporting ? (uint8_t *)&original : (uint8_t *)&trace_input;
    src.hw_frames_ctx = &varef;
    src.data[3] = (uint8_t *)(uintptr_t)83;
    printf("%03d route=%d mode=%d flags=%d fault=%s/%d", ++cases, route, mode, flags, failure ? failure : "-", nth);
    ret = exporting ? ff_hwcontext_type_vulkan.map_from(&fc, &dst, &src, flags)
                    : ff_hwcontext_type_vulkan.map_to(&fc, &dst, &src, flags);
    printf(" result(%d,%d,%d,%d)", ret, dst.width, dst.height, !!dst.data[0]);
    if (!ret && trace_map.unmap) {
        if (exporting) show_descriptor(trace_map.priv);
        else show_vk(trace_map.priv);
        trace_map.unmap(&fc, &trace_map);
    }
    printf(" calls=%d\n", trace_calls);
    if (expect_error != (ret < 0) || (failure && trace_seen < nth) ||
        (mode == NO_MODIFIER && (ret != AVERROR(ENOSYS) || trace_calls))) {
        fprintf(stderr, "case %d returned %d, reached fault %d times\n", cases, ret, trace_seen);
        return 1;
    }
    return 0;
}
int main(void)
{
    int errs = 0, rw = AV_HWFRAME_MAP_READ | AV_HWFRAME_MAP_WRITE;
    av_log_set_level(AV_LOG_QUIET);
    for (int r = IMPORT; r <= VA_EXPORT; r++)
        for (int m = NORMAL; m <= ONE_OBJECT; m++)
            for (int flags = 0; flags <= rw; flags++)
                errs += check(r, m, flags, NULL, 1, 0);
    for (int r = IMPORT; r <= VA_EXPORT; r++)
        errs += check(r, NO_MODIFIER, rw, NULL, 1, 1);
    const uint32_t imported_formats[] = {
        DRM_FORMAT_R8, DRM_FORMAT_R16, DRM_FORMAT_GR88, DRM_FORMAT_RG88,
        DRM_FORMAT_GR1616, DRM_FORMAT_RG1616, DRM_FORMAT_ARGB8888, DRM_FORMAT_XRGB8888,
        DRM_FORMAT_ABGR8888, DRM_FORMAT_XBGR8888, DRM_FORMAT_ARGB2101010, DRM_FORMAT_ABGR2101010,
        DRM_FORMAT_XRGB2101010, DRM_FORMAT_XBGR2101010,
#ifdef DRM_FORMAT_XYUV8888
        DRM_FORMAT_XYUV8888, DRM_FORMAT_XVYU2101010, DRM_FORMAT_XVYU12_16161616, DRM_FORMAT_XVYU16161616,
#endif
    };
    for (int i = 0; i < FF_ARRAY_ELEMS(imported_formats); i++) {
        input_format = imported_formats[i];
        errs += check(IMPORT, FOUR_INPUT_PLANES, rw, NULL, 1, 0);
    }
    input_format = DRM_FORMAT_R8;
    const char *import_faults[] = { "vk-frame-alloc", "format-properties", "create-image", "timeline-sem",
        "fd-properties", "alloc-memory", "bind-images", "map-create", "sync-file", "binary-sem", "import-sem",
        "dep-sems", "dep-frame", "exec-submit" };
    for (int i = 0; i < FF_ARRAY_ELEMS(import_faults); i++) {
        errs += check(IMPORT, NORMAL, rw, import_faults[i], 1, 1);
        if ((i >= 1 && i <= 5) || (i >= 8 && i <= 10))
            errs += check(IMPORT, NORMAL, rw, import_faults[i], 2, 1);
    }
    const char *export_faults[] = { "descriptor-alloc", "prepare", "map-create", "get-modifier", "export-fd" };
    for (int i = 0; i < FF_ARRAY_ELEMS(export_faults); i++)
        errs += check(EXPORT, NORMAL, rw, export_faults[i], 1, 1);
    errs += check(EXPORT, NORMAL, rw, "export-fd", 2, 1);
    errs += check(EXPORT, NORMAL, rw, "wait-sems", 1, 0);
    errs += check(EXPORT, NORMAL, rw, "sync-file", 2, 0);
    errs += check(IMPORT, FALLBACK, rw, "prepare", 1, 1);
    errs += check(IMPORT, BAD_FORMAT, rw, NULL, 1, 1);
    errs += check(EXPORT, LARGE_PLANES, rw, NULL, 1, 1);
    errs += check(EXPORT, BAD_FORMAT, rw, NULL, 1, 1);
    for (int r = VA_IMPORT; r <= VA_EXPORT; r++) {
        errs += check(r, NORMAL, rw, "tmp-alloc", 1, 1);
        errs += check(r, NORMAL, rw, "va-map", 1, 1);
        errs += check(r, NORMAL, rw, "map-replace", 1, 1);
    }
    errs += check(VA_IMPORT, NORMAL, rw, "va-sync", 1, 0);
    errs += check(VA_IMPORT, NORMAL, rw, "create-image", 2, 1);
    errs += check(VA_EXPORT, NORMAL, rw, "get-modifier", 1, 1);
    fprintf(stderr, "%d cases, %d outcome mismatches\n", cases, errs);
    return !!errs;
}
