/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FFVkInstanceCall {
    AVHWDeviceContext *ctx;
    AVDictionary *options;
    enum FFVulkanDebugMode *debug;
    VkValidationFeatureEnableEXT features[3];
    VkValidationFeaturesEXT validation;
    VkInstanceCreateInfo info;
} FFVkInstanceCall;

#define IC VKDC_PTR(FFVkInstanceCall, s)
#define IP ((VulkanDevicePriv *)IC->ctx->hwctx)
#define IVK (&IP->vkctx.vkfn)

#if !CONFIG_VULKAN_STATIC
static const char *const ff_vkdc_libs[] = {
#if defined(_WIN32)
    "vulkan-1.dll",
#elif defined(__APPLE__)
    "libvulkan.dylib", "libvulkan.1.dylib", "libMoltenVK.dylib",
#else
    "libvulkan.so.1", "libvulkan.so",
#endif
};
#endif

bool ff_vkdci_loader_count(uint64_t *count)
{
#if CONFIG_VULKAN_STATIC
    *count = 0;
#else
    *count = FF_ARRAY_ELEMS(ff_vkdc_libs);
#endif
    return true;
}

bool ff_vkdci_open_loader(uint64_t ctx, uint64_t i, uint64_t *opened)
{
#if !CONFIG_VULKAN_STATIC
    VulkanDevicePriv *p = VKDC_PTR(AVHWDeviceContext, ctx)->hwctx;
    p->libvulkan = dlopen(ff_vkdc_libs[i], RTLD_NOW | RTLD_LOCAL);
    *opened = !!p->libvulkan;
#endif
    return true;
}

bool ff_vkdci_set_proc(uint64_t ctx)
{
    VulkanDevicePriv *p = VKDC_PTR(AVHWDeviceContext, ctx)->hwctx;
#if CONFIG_VULKAN_STATIC
    p->p.get_proc_addr = vkGetInstanceProcAddr;
#else
    p->p.get_proc_addr = (PFN_vkGetInstanceProcAddr)dlsym(p->libvulkan, "vkGetInstanceProcAddr");
#endif
    return true;
}

bool ff_vkdci_loader_error(uint64_t ctx, uint64_t *status)
{
    av_log(VKDC_PTR(AVHWDeviceContext, ctx), AV_LOG_ERROR, "Unable to open the libvulkan library!\n");
    *status = AVERROR_UNKNOWN;
    return true;
}

bool ff_vkdci_state(uint64_t s, uint64_t *ctx, uint64_t *has_proc)
{
    *ctx = VKDC_WORD(IC->ctx);
    *has_proc = !!IP->p.get_proc_addr;
    return true;
}

bool ff_vkdci_functions(uint64_t s, uint64_t instance, uint64_t *status)
{
    *status = ff_vk_load_functions(IC->ctx, IVK, IP->vkctx.extensions, instance, 0);
    return true;
}

bool ff_vkdci_layers(uint64_t s, uint64_t *status, uint64_t *debug)
{
    *status = check_layers(IC->ctx, IC->options, &IC->info.ppEnabledLayerNames, &IC->info.enabledLayerCount, IC->debug);
    *debug = *IC->debug;
    return true;
}

bool ff_vkdci_extensions(uint64_t s, uint64_t *status, uint64_t *names, uint64_t *count)
{
    *status = check_extensions(IC->ctx, 0, IC->options, &IC->info.ppEnabledExtensionNames,
                               &IC->info.enabledExtensionCount, *IC->debug);
    IP->p.enabled_inst_extensions = IC->info.ppEnabledExtensionNames;
    IP->p.nb_enabled_inst_extensions = IC->info.enabledExtensionCount;
    *names = VKDC_WORD(IC->info.ppEnabledExtensionNames);
    *count = IC->info.enabledExtensionCount;
    return true;
}

bool ff_vkdci_validation(uint64_t s, uint64_t a, uint64_t b, uint64_t c, uint64_t count)
{
    IC->features[0] = a;
    IC->features[1] = b;
    IC->features[2] = c;
    IC->validation.sType = VK_STRUCTURE_TYPE_VALIDATION_FEATURES_EXT;
    IC->validation.pEnabledValidationFeatures = IC->features;
    IC->validation.enabledValidationFeatureCount = count;
    IC->info.pNext = &IC->validation;
    return true;
}

bool ff_vkdci_portability(uint64_t *name)
{
#ifdef __APPLE__
    *name = VKDC_WORD(VK_KHR_PORTABILITY_ENUMERATION_EXTENSION_NAME);
#else
    *name = 0;
#endif
    return true;
}

bool ff_vkdci_extension_name(uint64_t names, uint64_t i, uint64_t *value)
{
    *value = VKDC_WORD(VKDC_PTR(const char * const, names)[i]);
    return true;
}

bool ff_vkdci_portable(uint64_t s)
{
#ifdef __APPLE__
    IC->info.flags |= VK_INSTANCE_CREATE_ENUMERATE_PORTABILITY_BIT_KHR;
#endif
    return true;
}

bool ff_vkdci_create(uint64_t s, uint64_t *result)
{
    *result = IVK->CreateInstance(&IC->info, IP->p.alloc, &IP->p.inst);
    return true;
}

bool ff_vkdci_message(uint64_t s, uint64_t event, uint64_t ret, uint64_t *external)
{
    switch (event) {
    case 0: av_log(IC->ctx, AV_LOG_ERROR, "Unable to load instance enumeration functions!\n"); break;
    case 1: av_log(IC->ctx, AV_LOG_ERROR, "Instance creation failure: %s\n", ff_vk_ret2str((VkResult)ret)); break;
    case 2: av_log(IC->ctx, AV_LOG_ERROR, "Unable to load instance functions!\n"); break;
    }
    *external = AVERROR_EXTERNAL;
    return true;
}

bool ff_vkdci_messenger(uint64_t s)
{
    VkDebugUtilsMessengerCreateInfoEXT dbg = {
        .sType = VK_STRUCTURE_TYPE_DEBUG_UTILS_MESSENGER_CREATE_INFO_EXT,
        .messageSeverity = VK_DEBUG_UTILS_MESSAGE_SEVERITY_VERBOSE_BIT_EXT |
                           VK_DEBUG_UTILS_MESSAGE_SEVERITY_INFO_BIT_EXT |
                           VK_DEBUG_UTILS_MESSAGE_SEVERITY_WARNING_BIT_EXT |
                           VK_DEBUG_UTILS_MESSAGE_SEVERITY_ERROR_BIT_EXT,
        .messageType = VK_DEBUG_UTILS_MESSAGE_TYPE_GENERAL_BIT_EXT |
                       VK_DEBUG_UTILS_MESSAGE_TYPE_VALIDATION_BIT_EXT |
                       VK_DEBUG_UTILS_MESSAGE_TYPE_PERFORMANCE_BIT_EXT,
        .pfnUserCallback = vk_dbg_callback, .pUserData = IC->ctx,
    };
    IVK->CreateDebugUtilsMessengerEXT(IP->p.inst, &dbg, IP->p.alloc, &IP->debug_ctx);
    return true;
}

bool ff_vkdci_enabled_layers(uint64_t s, uint64_t *names, uint64_t *count)
{
    *names = VKDC_WORD(IC->info.ppEnabledLayerNames);
    *count = IC->info.enabledLayerCount;
    return true;
}

static int create_instance(AVHWDeviceContext *ctx, AVDictionary *opts, enum FFVulkanDebugMode *debug_mode)
{
    static const VkApplicationInfo app = {
        .sType = VK_STRUCTURE_TYPE_APPLICATION_INFO,
        .pApplicationName = "ffmpeg", .pEngineName = "libavutil",
        .applicationVersion = VK_MAKE_VERSION(LIBAVUTIL_VERSION_MAJOR, LIBAVUTIL_VERSION_MINOR, LIBAVUTIL_VERSION_MICRO),
        .engineVersion = VK_MAKE_VERSION(LIBAVUTIL_VERSION_MAJOR, LIBAVUTIL_VERSION_MINOR, LIBAVUTIL_VERSION_MICRO),
        .apiVersion = VK_API_VERSION_1_3,
    };
    FFVkInstanceCall call = { .ctx = ctx, .options = opts, .debug = debug_mode,
                              .info = { .sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &app } };
    uint64_t status;
    av_assert0(vive_vkdci_instance(VKDC_WORD(&call), &status));
    return (int)status;
}

#undef IVK
#undef IP
#undef IC
