/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include VIVE_VK_BACKEND_SOURCE

static VkResult count_result, enumeration_result;
static unsigned gpu_count = 3;
static const char *const extensions[] = {
    VK_KHR_PUSH_DESCRIPTOR_EXTENSION_NAME,
    VK_EXT_SHADER_OBJECT_EXTENSION_NAME,
    VK_EXT_HOST_IMAGE_COPY_EXTENSION_NAME,
    VK_EXT_DEBUG_UTILS_EXTENSION_NAME,
#ifdef VK_KHR_shader_relaxed_extended_instruction
    VK_KHR_SHADER_RELAXED_EXTENDED_INSTRUCTION_EXTENSION_NAME,
#endif
    "custom",
};
static unsigned extension_count = FF_ARRAY_ELEMS(extensions);
static const char *const layers[] = { "custom", "VK_LAYER_KHRONOS_validation", "tail" };
static unsigned layer_count = FF_ARRAY_ELEMS(layers);

static VKAPI_ATTR VkResult VKAPI_CALL instance_exts(const char *layer, uint32_t *count, VkExtensionProperties *props)
{
    *count = extension_count;
    if (props)
        for (unsigned i = 0; i < *count; i++)
            snprintf(props[i].extensionName, sizeof(props[i].extensionName), "%s", extensions[i]);
    return VK_SUCCESS;
}

static VKAPI_ATTR VkResult VKAPI_CALL device_exts(VkPhysicalDevice d, const char *layer, uint32_t *count, VkExtensionProperties *props)
{
    return instance_exts(layer, count, props);
}

static VKAPI_ATTR VkResult VKAPI_CALL instance_layers(uint32_t *count, VkLayerProperties *props)
{
    *count = layer_count;
    if (props)
        for (unsigned i = 0; i < *count; i++)
            snprintf(props[i].layerName, sizeof(props[i].layerName), "%s", layers[i]);
    return VK_SUCCESS;
}

static VKAPI_ATTR VkResult VKAPI_CALL enumerate(VkInstance inst, uint32_t *count, VkPhysicalDevice *devices)
{
    *count = gpu_count;
    if (!devices)
        return count_result;
    for (unsigned i = 0; i < *count; i++)
        devices[i] = (VkPhysicalDevice)(uintptr_t)(i + 1);
    return enumeration_result;
}

static VKAPI_ATTR void VKAPI_CALL get_props(VkPhysicalDevice device, VkPhysicalDeviceProperties2 *props)
{
    unsigned id = (uintptr_t)device;
    VkPhysicalDeviceIDProperties *ids = props->pNext;
    VkPhysicalDeviceDriverProperties *driver = ids->pNext;
    VkPhysicalDeviceDrmPropertiesEXT *drm = driver->pNext;
    av_assert0(props->sType == VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2 &&
               ids->sType == VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_ID_PROPERTIES &&
               driver->sType == VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DRIVER_PROPERTIES);
    memset(ids->deviceUUID, '0' + id, sizeof(ids->deviceUUID));
    snprintf(props->properties.deviceName, sizeof(props->properties.deviceName), "test-device-%u", id);
    props->properties.deviceID = 0x100 + id;
    props->properties.vendorID = 0x200 + id;
    props->properties.deviceType = id == 3 ? 999 : id;
    snprintf(driver->driverName, sizeof(driver->driverName), "driver-%u", id);
    if (drm) {
        av_assert0(drm->sType == VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DRM_PROPERTIES_EXT);
        drm->primaryMajor = 226;
        drm->primaryMinor = id;
        drm->renderMajor = 226;
        drm->renderMinor = 128 + id;
    }
}

static void transcript(void *ctx, int level, const char *fmt, va_list args)
{
    printf("log %d ", level);
    vprintf(fmt, args);
}

static void show_names(const char *label, int status, int mode, const char *const *names, unsigned count)
{
    printf("%s %d %d %u", label, status, mode, count);
    for (unsigned i = 0; i < count; i++)
        printf(" [%s]", names[i]);
    putchar('\n');
}

static VkResult create_result;
static void *instance_user;

static VKAPI_ATTR VkResult VKAPI_CALL capture_instance(const VkInstanceCreateInfo *info,
    const VkAllocationCallbacks *alloc, VkInstance *instance)
{
    const VkApplicationInfo *app = info->pApplicationInfo;
    const VkValidationFeaturesEXT *features = info->pNext;
    printf("instance %s %s %u %u %u flags %u allocator %u\n", app->pApplicationName, app->pEngineName,
           app->applicationVersion, app->engineVersion, app->apiVersion, info->flags, !!alloc);
    show_names("instance-layers", 0, 0, info->ppEnabledLayerNames, info->enabledLayerCount);
    show_names("instance-exts", 0, 0, info->ppEnabledExtensionNames, info->enabledExtensionCount);
    if (features) {
        printf("features %u %u", features->sType, features->enabledValidationFeatureCount);
        for (unsigned i = 0; i < features->enabledValidationFeatureCount; i++)
            printf(" %u", features->pEnabledValidationFeatures[i]);
        putchar('\n');
    }
    if (create_result == VK_SUCCESS)
        *instance = (VkInstance)(uintptr_t)1;
    return create_result;
}

static VKAPI_ATTR VkResult VKAPI_CALL capture_messenger(VkInstance instance,
    const VkDebugUtilsMessengerCreateInfoEXT *info, const VkAllocationCallbacks *alloc, VkDebugUtilsMessengerEXT *messenger)
{
    printf("messenger %u %u %u %u %u %u %u\n", info->sType, info->messageSeverity, info->messageType,
           info->pfnUserCallback == vk_dbg_callback, info->pUserData == instance_user, !!alloc, !!instance);
    *messenger = (VkDebugUtilsMessengerEXT)(uintptr_t)2;
    return VK_SUCCESS;
}

static VKAPI_ATTR PFN_vkVoidFunction VKAPI_CALL instance_proc(VkInstance instance, const char *name)
{
    if (!strcmp(name, "vkEnumerateInstanceLayerProperties")) return (PFN_vkVoidFunction)instance_layers;
    if (!strcmp(name, "vkEnumerateInstanceExtensionProperties")) return (PFN_vkVoidFunction)instance_exts;
    if (!strcmp(name, "vkCreateInstance")) return (PFN_vkVoidFunction)capture_instance;
    if (instance && !strcmp(name, "vkCreateDebugUtilsMessengerEXT")) return (PFN_vkVoidFunction)capture_messenger;
    return NULL;
}

static void instance_case(const char *debug, enum FFVulkanDebugMode initial, int expected, uint64_t flags)
{
    VulkanDevicePriv p = { 0 };
    AVHWDeviceContext ctx = { .hwctx = &p };
    enum FFVulkanDebugMode mode = initial;
    AVDictionary *opts = NULL;
    p.p.get_proc_addr = instance_proc;
    p.vkctx.extensions = flags;
    av_dict_set(&opts, "debug", debug, 0);
    av_dict_set(&opts, "instance_extensions", "custom", 0);
    instance_user = &ctx;
    int status = create_instance(&ctx, opts, &mode);
    printf("created %d %d %d %d %d\n", status, mode, !!p.p.inst, !!p.debug_ctx, p.p.nb_enabled_inst_extensions);
    av_assert0(status == expected);
    RELEASE_PROPS(p.p.enabled_inst_extensions, p.p.nb_enabled_inst_extensions);
    av_dict_free(&opts);
}

static void layer_case(AVHWDeviceContext *ctx, const char *debug, const char *requested)
{
    AVDictionary *options = NULL;
    const char *const *names = NULL;
    uint32_t n = 0;
    enum FFVulkanDebugMode mode = 99;
    av_dict_set(&options, "debug", debug, 0);
    av_dict_set(&options, "layers", requested, 0);
    int status = check_layers(ctx, options, &names, &n, &mode);
    show_names("layers", status, mode, names, n);
    RELEASE_PROPS(names, n);
    av_dict_free(&options);
}

static void ext_case(AVHWDeviceContext *ctx, int dev, int debug, const char *requested)
{
    VulkanDevicePriv *p = ctx->hwctx;
    AVDictionary *options = NULL;
    const char *const *names = NULL;
    uint32_t n = 0;
    p->vkctx.extensions = 0;
    av_dict_set(&options, dev ? "device_extensions" : "instance_extensions", requested, 0);
    int status = check_extensions(ctx, dev, options, &names, &n, debug);
    show_names("extensions", status, debug, names, n);
    printf("flags %" PRIu64 "\n", (uint64_t)p->vkctx.extensions);
    RELEASE_PROPS(names, n);
    av_dict_free(&options);
}

static void selection_case(AVHWDeviceContext *ctx, VulkanDeviceSelection selection)
{
    VulkanDevicePriv *p = ctx->hwctx;
    p->p.phys_dev = VK_NULL_HANDLE;
    int status = find_device(ctx, &selection);
    printf("selection %d %" PRIuPTR " %s %u\n", status, (uintptr_t)p->p.phys_dev,
           p->p.phys_dev ? p->dprops.driverName : "", !!(p->props.pNext || p->dprops.pNext));
}

int main(void)
{
    VulkanDevicePriv priv = { 0 };
    AVHWDeviceContext ctx = { .hwctx = &priv };
    AVBufferRef *real = NULL;
    av_log_set_callback(transcript);
    av_log_set_level(AV_LOG_DEBUG);
    priv.vkctx.vkfn.EnumerateInstanceExtensionProperties = instance_exts;
    priv.vkctx.vkfn.EnumerateDeviceExtensionProperties = device_exts;
    priv.vkctx.vkfn.EnumerateInstanceLayerProperties = instance_layers;
    priv.vkctx.vkfn.EnumeratePhysicalDevices = enumerate;
    priv.vkctx.vkfn.GetPhysicalDeviceProperties2 = get_props;
    priv.mprops.memoryTypeCount = 3;
    priv.mprops.memoryHeapCount = 3;
    priv.mprops.memoryTypes[0] = (VkMemoryType){ VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT, 0 };
    priv.mprops.memoryTypes[1] = (VkMemoryType){ VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT | VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT, 1 };
    priv.mprops.memoryTypes[2] = (VkMemoryType){ VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT, 2 };
    priv.mprops.memoryHeaps[0].size = 8192;
    priv.mprops.memoryHeaps[1].size = 8192 - 1023;
    priv.mprops.memoryHeaps[2].size = 32768;

    int n = -1;
    const char **names = av_vk_get_optional_instance_extensions(&n);
    av_assert0(names);
    show_names("optional-instance", 0, 0, names, n);
    av_free(names);
    names = av_vk_get_optional_device_extensions(&n);
    av_assert0(names);
    show_names("optional-device", 0, 0, names, n);
    av_free(names);
    layer_case(&ctx, NULL, NULL);
    layer_case(&ctx, "validate", "custom+VK_LAYER_KHRONOS_validation+bad");
    layer_case(&ctx, "printf", NULL);
    layer_case(&ctx, "practices", "tail");
    layer_case(&ctx, "0", "custom++VK_LAYER_KHRONOS_validation+tail");
    layer_case(&ctx, " 2", NULL);
    layer_case(&ctx, "-1", NULL);
    layer_case(&ctx, "4", NULL);
    layer_case(&ctx, "1x", NULL);
    layer_case(&ctx, "", NULL);
    layer_case(&ctx, NULL, "custom+missing");
    layer_count = 1;
    layer_case(&ctx, "1", NULL);
    for (int mode = 0; mode < 4; mode++) {
        ext_case(&ctx, 0, mode, "custom+absent+custom");
        ext_case(&ctx, 1, mode, "custom+absent");
    }
    priv.mprops.memoryHeaps[1].size--;
    ext_case(&ctx, 1, 0, NULL);
    extension_count = 3;
    ext_case(&ctx, 0, 1, NULL);
    ext_case(&ctx, 1, 2, NULL);

    layer_count = FF_ARRAY_ELEMS(layers);
    extension_count = FF_ARRAY_ELEMS(extensions);
    instance_case(NULL, FF_VULKAN_DEBUG_PRINTF, 0, 0);
    instance_case("validate", FF_VULKAN_DEBUG_NONE, 0, 0);
    instance_case("printf", FF_VULKAN_DEBUG_NONE, 0, 0);
    instance_case("practices", FF_VULKAN_DEBUG_NONE, 0, 0);
    instance_case("bad", FF_VULKAN_DEBUG_NONE, AVERROR(EINVAL), 0);
    extension_count = 2;
    instance_case("validate", FF_VULKAN_DEBUG_NONE, AVERROR(EINVAL), 0);
    extension_count = FF_ARRAY_ELEMS(extensions);
    create_result = VK_ERROR_INCOMPATIBLE_DRIVER;
    instance_case("printf", FF_VULKAN_DEBUG_NONE, AVERROR_EXTERNAL, 0);
    create_result = VK_SUCCESS;
    instance_case("practices", FF_VULKAN_DEBUG_NONE, AVERROR_EXTERNAL, FF_VK_EXT_VIDEO_QUEUE);

    priv.vkctx.extensions = FF_VK_EXT_DEVICE_DRM;
    VulkanDeviceSelection uuid = { .has_uuid = 1, .has_drm = 1, .name = "test-device-1" };
    memset(uuid.uuid, '2', sizeof(uuid.uuid));
    selection_case(&ctx, uuid);
    uuid.uuid[0] = 'x';
    selection_case(&ctx, uuid);
    selection_case(&ctx, (VulkanDeviceSelection){ .has_drm = 1, .drm_major = 226, .drm_minor = 131 });
    selection_case(&ctx, (VulkanDeviceSelection){ .has_drm = 1, .drm_major = 226, .drm_minor = 2 });
    selection_case(&ctx, (VulkanDeviceSelection){ .has_drm = 1, .drm_major = 227, .drm_minor = 2 });
    priv.vkctx.extensions = 0;
    selection_case(&ctx, (VulkanDeviceSelection){ .has_drm = 1, .name = "device-3" });
    selection_case(&ctx, (VulkanDeviceSelection){ .name = "device", .pci_device = 0x103 });
    selection_case(&ctx, (VulkanDeviceSelection){ .name = "missing" });
    selection_case(&ctx, (VulkanDeviceSelection){ .pci_device = 0x102, .vendor_id = 0x203 });
    selection_case(&ctx, (VulkanDeviceSelection){ .pci_device = 0x333 });
    selection_case(&ctx, (VulkanDeviceSelection){ .vendor_id = 0x203 });
    selection_case(&ctx, (VulkanDeviceSelection){ .vendor_id = 0x333 });
    selection_case(&ctx, (VulkanDeviceSelection){ .index = 1 });
    selection_case(&ctx, (VulkanDeviceSelection){ .index = -1 });
    selection_case(&ctx, (VulkanDeviceSelection){ .index = 3 });
    enumeration_result = VK_INCOMPLETE;
    selection_case(&ctx, (VulkanDeviceSelection){ 0 });
    count_result = VK_ERROR_INITIALIZATION_FAILED;
    selection_case(&ctx, (VulkanDeviceSelection){ 0 });
    count_result = VK_SUCCESS;
    gpu_count = 0;
    selection_case(&ctx, (VulkanDeviceSelection){ 0 });
    VkDebugUtilsLabelEXT labels[] = { { .pLabelName = "begin" }, { .pLabelName = "draw" } };
    VkDebugUtilsMessengerCallbackDataEXT msg = {
        .pMessage = "diagnostic", .cmdBufLabelCount = 2, .pCmdBufLabels = labels,
    };
    unsigned severities[] = { 1, 16, 256, 4096, 0 };
    for (int i = 0; i < FF_ARRAY_ELEMS(severities); i++)
        vk_dbg_callback(severities[i], 0, &msg, &ctx);
    msg.messageIdNumber = 0x086974c1;
    vk_dbg_callback(4096, 0, &msg, &ctx);
    msg.messageIdNumber = (int32_t)0xfd92477a;
    vk_dbg_callback(4096, 0, &msg, &ctx);

    av_log_set_callback(av_log_default_callback);
    av_log_set_level(AV_LOG_ERROR);
    int status = av_hwdevice_ctx_create(&real, AV_HWDEVICE_TYPE_VULKAN, NULL, NULL, 0);
    if (status < 0) {
        fprintf(stderr, "real Vulkan device creation returned %d\n", status);
        return 1;
    }
    AVHWDeviceContext *real_ctx = (AVHWDeviceContext *)real->data;
    VulkanDevicePriv *p = real_ctx->hwctx;
    printf("real %s %s %d %d\n", p->props.properties.deviceName, p->dprops.driverName,
           p->p.nb_enabled_inst_extensions, p->p.nb_enabled_dev_extensions);
    av_buffer_unref(&real);
    return 0;
}
