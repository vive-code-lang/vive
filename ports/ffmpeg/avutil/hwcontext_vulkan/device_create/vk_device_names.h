/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FFVkNameCall {
    AVHWDeviceContext *ctx;
    AVDictionary *options;
    const char * const **destination;
    uint32_t *count;
    enum FFVulkanDebugMode *mode;
    unsigned kind; /* instance extensions, device extensions, layers */
    uint32_t supported;
    char *save;
} FFVkNameCall;

#define NC VKDC_PTR(FFVkNameCall, s)
#define NP ((VulkanDevicePriv *)NC->ctx->hwctx)
#define CATALOG(dev) ((dev) ? optional_device_exts : optional_instance_exts)

bool ff_vkdcn_count_optional(uint64_t dev, uint64_t *n)
{
    *n = (dev ? FF_ARRAY_ELEMS(optional_device_exts) : FF_ARRAY_ELEMS(optional_instance_exts)) - 1;
    return true;
}

bool ff_vkdcn_optional_name(uint64_t dev, uint64_t i, uint64_t *name)
{
    *name = VKDC_WORD(CATALOG(dev)[i].name);
    return true;
}

bool ff_vkdcn_allocate_names(uint64_t n, uint64_t *list)
{
    *list = VKDC_WORD(av_malloc_array(n, sizeof(const char *)));
    return true;
}

bool ff_vkdcn_put_name(uint64_t list, uint64_t i, uint64_t name)
{
    VKDC_PTR(const char *, list)[i] = VKDC_PTR(const char, name);
    return true;
}

bool ff_vkdcn_set_count(uint64_t output, uint64_t n)
{
    *VKDC_PTR(int, output) = n;
    return true;
}

bool ff_vkdcn_release_name(uint64_t list, uint64_t i)
{
    av_free((void *)VKDC_PTR(const char *const, list)[i]);
    return true;
}

bool ff_vkdcn_free_ptr(uint64_t ptr)
{
    av_free(VKDC_PTR(void, ptr));
    return true;
}

bool ff_vkdcn_grow(uint64_t list, uint64_t n, uint64_t *grown)
{
    *grown = VKDC_WORD(av_realloc_array(VKDC_PTR(void, list), n, sizeof(const char *)));
    return true;
}

bool ff_vkdcn_memory_count(uint64_t ctx, uint64_t *count)
{
    VulkanDevicePriv *p = VKDC_PTR(AVHWDeviceContext, ctx)->hwctx;
    av_assert0(p->mprops.memoryTypeCount);
    *count = p->mprops.memoryTypeCount;
    return true;
}

bool ff_vkdcn_memory_type(uint64_t ctx, uint64_t i, uint64_t *flags, uint64_t *size)
{
    VulkanDevicePriv *p = VKDC_PTR(AVHWDeviceContext, ctx)->hwctx;
    const VkMemoryType *type = &p->mprops.memoryTypes[i];
    *flags = type->propertyFlags;
    *size = p->mprops.memoryHeaps[type->heapIndex].size;
    return true;
}

bool ff_vkdcn_msg_count(uint64_t data, uint64_t *count)
{
    *count = VKDC_PTR(const VkDebugUtilsMessengerCallbackDataEXT, data)->cmdBufLabelCount;
    return true;
}

bool ff_vkdcn_log_message(uint64_t ctx, uint64_t data, uint64_t level)
{
    av_log(VKDC_PTR(void, ctx), level, "%s\n",
           VKDC_PTR(const VkDebugUtilsMessengerCallbackDataEXT, data)->pMessage);
    return true;
}

bool ff_vkdcn_log_label(uint64_t ctx, uint64_t data, uint64_t level, uint64_t i)
{
    av_log(VKDC_PTR(void, ctx), level, "\t%i: %s\n", (int)i,
           VKDC_PTR(const VkDebugUtilsMessengerCallbackDataEXT, data)->pCmdBufLabels[i].pLabelName);
    return true;
}

bool ff_vkdcn_errors(uint64_t *nomem, uint64_t *invalid, uint64_t *unsupported)
{
    *nomem = AVERROR(ENOMEM);
    *invalid = AVERROR(EINVAL);
    *unsupported = AVERROR(ENOTSUP);
    return true;
}

bool ff_vkdcn_special(uint64_t which, uint64_t *name)
{
    static const char *const names[] = {
        VK_EXT_HOST_IMAGE_COPY_EXTENSION_NAME,
        VK_EXT_SHADER_OBJECT_EXTENSION_NAME,
        VK_EXT_DEBUG_UTILS_EXTENSION_NAME,
#ifdef VK_KHR_shader_relaxed_extended_instruction
        VK_KHR_SHADER_RELAXED_EXTENDED_INSTRUCTION_EXTENSION_NAME,
#else
        NULL,
#endif
        "VK_LAYER_KHRONOS_validation", "validate", "printf", "practices",
    };
    *name = VKDC_WORD(names[which]);
    return true;
}

bool ff_vkdcn_equal(uint64_t a, uint64_t b, uint64_t *same)
{
    *same = !strcmp(VKDC_PTR(const char, a), VKDC_PTR(const char, b));
    return true;
}

bool ff_vkdcn_enumerate(uint64_t s, uint64_t output, uint64_t *n)
{
    FFVulkanFunctions *vk = &NP->vkctx.vkfn;
    switch (NC->kind) {
    case 0: vk->EnumerateInstanceExtensionProperties(NULL, &NC->supported, VKDC_PTR(void, output)); break;
    case 1: vk->EnumerateDeviceExtensionProperties(NP->p.phys_dev, NULL, &NC->supported, VKDC_PTR(void, output)); break;
    case 2: vk->EnumerateInstanceLayerProperties(&NC->supported, VKDC_PTR(void, output)); break;
    }
    *n = NC->supported;
    return true;
}

bool ff_vkdcn_properties(uint64_t s, uint64_t n, uint64_t *storage)
{
    size_t size = NC->kind == 2 ? sizeof(VkLayerProperties) : sizeof(VkExtensionProperties);
    *storage = VKDC_WORD(av_malloc_array(n, size));
    return true;
}

bool ff_vkdcn_property(uint64_t s, uint64_t storage, uint64_t i, uint64_t *name)
{
    *name = NC->kind == 2 ? VKDC_WORD(VKDC_PTR(VkLayerProperties, storage)[i].layerName)
                          : VKDC_WORD(VKDC_PTR(VkExtensionProperties, storage)[i].extensionName);
    return true;
}

static const char *ff_vkdc_option(AVDictionary *opts, const char *key)
{
    const AVDictionaryEntry *entry = av_dict_get(opts, key, NULL, 0);
    return entry ? entry->value : NULL;
}

bool ff_vkdcn_requested(uint64_t s, uint64_t *name)
{
    static const char *const keys[] = { "instance_extensions", "device_extensions", "layers" };
    *name = VKDC_WORD(ff_vkdc_option(NC->options, keys[NC->kind]));
    return true;
}

bool ff_vkdcn_debug_option(uint64_t s, uint64_t *name)
{
    *name = VKDC_WORD(ff_vkdc_option(NC->options, "debug"));
    return true;
}

bool ff_vkdcn_debug_number(uint64_t name, uint64_t *idx, uint64_t *consumed, uint64_t *trailing)
{
    const char *value = VKDC_PTR(const char, name);
    char *end;
    *idx = (int)strtol(value, &end, 10);
    *consumed = end != value;
    *trailing = (unsigned char)*end;
    return true;
}

bool ff_vkdcn_duplicate(uint64_t ptr, uint64_t *copy)
{
    *copy = VKDC_WORD(av_strdup(VKDC_PTR(const char, ptr)));
    return true;
}

bool ff_vkdcn_token(uint64_t s, uint64_t start, uint64_t *name)
{
    *name = VKDC_WORD(av_strtok(VKDC_PTR(char, start), "+", &NC->save));
    return true;
}

bool ff_vkdcn_enable(uint64_t s, uint64_t dev, uint64_t i)
{
    NP->vkctx.extensions |= CATALOG(dev)[i].flag;
    return true;
}

bool ff_vkdcn_publish(uint64_t s, uint64_t list, uint64_t count)
{
    *NC->destination = VKDC_PTR(const char * const, list);
    *NC->count = count;
    return true;
}

bool ff_vkdcn_mode(uint64_t s, uint64_t value)
{
    *NC->mode = value;
    return true;
}

bool ff_vkdcn_report(uint64_t s, uint64_t event, uint64_t text)
{
    const char *str = VKDC_PTR(const char, text);
    const char *mod = NC->kind ? "device" : "instance";
    AVHWDeviceContext *ctx = NC->ctx;
    switch (event) {
    case 0: av_log(ctx, AV_LOG_VERBOSE, "Using %s extension %s\n", mod, str); break;
    case 1: av_log(ctx, AV_LOG_ERROR, "Debug extension \"%s\" not found!\n", str); break;
    case 2: av_log(ctx, AV_LOG_ERROR, "Debug_printf/profile enabled, but extension \"%s\" not found!\n", str); break;
    case 3: av_log(ctx, AV_LOG_VERBOSE, "Using %s extension \"%s\"\n", mod, str); break;
    case 4: av_log(ctx, AV_LOG_WARNING, "%s extension \"%s\" not found, excluding.\n", mod, str); break;
    case 5: av_log(ctx, AV_LOG_VERBOSE, "Supported layers:\n"); break;
    case 6: av_log(ctx, AV_LOG_VERBOSE, "\t%s\n", str); break;
    case 7: av_log(ctx, AV_LOG_ERROR, "Invalid debugging mode \"%s\"\n", str); break;
    case 8: av_log(ctx, AV_LOG_ERROR, "Validation Layer \"%s\" not supported\n", str); break;
    case 9: av_log(ctx, AV_LOG_VERBOSE, "Standard validation layer %s is enabled\n", str); break;
    case 10: av_log(ctx, AV_LOG_ERROR, "Layer \"%s\" not supported\n", str); break;
    case 11: av_log(ctx, AV_LOG_VERBOSE, "Using layer: %s\n", str); break;
    }
    return true;
}

static const char **ff_vkdc_optional(int device, int *count)
{
    uint64_t result;
    av_assert0(vive_vkdcn_optional(device, VKDC_WORD(count), &result));
    return VKDC_PTR(const char *, result);
}

const char **av_vk_get_optional_instance_extensions(int *count)
{
    return ff_vkdc_optional(0, count);
}

const char **av_vk_get_optional_device_extensions(int *count)
{
    return ff_vkdc_optional(1, count);
}

static VKAPI_ATTR VkBool32 VKAPI_CALL vk_dbg_callback(VkDebugUtilsMessageSeverityFlagBitsEXT severity,
    VkDebugUtilsMessageTypeFlagsEXT messageType, const VkDebugUtilsMessengerCallbackDataEXT *data, void *ctx)
{
    av_assert0(vive_vkdcn_debug_log(VKDC_WORD(ctx), VKDC_WORD(data), (uint32_t)data->messageIdNumber, severity));
    return VK_FALSE;
}

#define RELEASE_PROPS(props, count) av_assert0(vive_vkdcn_release(VKDC_WORD(props), (count)))

static int check_extensions(AVHWDeviceContext *ctx, int dev, AVDictionary *opts,
                            const char *const **dst, uint32_t *num, enum FFVulkanDebugMode debug_mode)
{
    FFVkNameCall call = { .ctx = ctx, .options = opts, .destination = dst, .count = num, .kind = dev };
    uint64_t status;
    av_assert0(vive_vkdcn_extensions(VKDC_WORD(&call), VKDC_WORD(ctx), dev, debug_mode, &status));
    return (int)status;
}

static int check_layers(AVHWDeviceContext *ctx, AVDictionary *opts, const char *const **dst,
                        uint32_t *num, enum FFVulkanDebugMode *debug_mode)
{
    FFVkNameCall call = { .ctx = ctx, .options = opts, .destination = dst, .count = num,
                          .mode = debug_mode, .kind = 2 };
    uint64_t status;
    av_assert0(vive_vkdcn_layers(VKDC_WORD(&call), &status));
    return (int)status;
}

#undef CATALOG
#undef NP
#undef NC
