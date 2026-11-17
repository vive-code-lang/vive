/* Shared test interposition inside the real native/checked renderer unit. */
static int device_case(const char *name)
{
    const char *test = getenv("VIVE_VK_CASE");
    return test && !strcmp(test, name);
}
static int calloc_calls;
static int survey_active;
static PFN_vkGetInstanceProcAddr actual_proc;
static AVVulkanDeviceContext *mutated_hw;
static AVVulkanDeviceQueueFamily saved_queue[3];
static int saved_count;
static void *observed_context;
static int freed_context;

static void *test_ctx_alloc(size_t size)
{
    void *ptr = device_case("factory") ? NULL : av_mallocz(size);
    if (size == sizeof(RendererContext)) observed_context = ptr;
    return ptr;
}
static void test_free(void *ptr)
{
    if (ptr && ptr == observed_context) { freed_context++; observed_context = NULL; }
    av_free(ptr);
}
static void *test_calloc(size_t n, size_t size)
{
    ++calloc_calls;
    if ((device_case("sdl-alloc") && calloc_calls == 1) ||
        (device_case("survey-alloc") && calloc_calls == 2)) return NULL;
    return av_calloc(n, size);
}
static SDL_bool test_extensions(SDL_Window *w, unsigned *n, const char **names)
{
    if (device_case("get-extensions") && !names) return SDL_FALSE;
    return SDL_Vulkan_GetInstanceExtensions(w,n,names);
}
static int test_dict(AVDictionary **dict, const char *key, const char *value, int flags)
{
    printf("dictionary %s %s\n", key, value);
    if ((device_case("instance-option") && !strcmp(key,"instance_extensions")) ||
        (device_case("device-option") && !strcmp(key,"device_extensions"))) {
        if (flags & AV_DICT_DONT_STRDUP_VAL) av_free((void *)value);
        return AVERROR(ENOMEM);
    }
    return av_dict_set(dict,key,value,flags);
}
static VKAPI_ATTR void VKAPI_CALL test_family_props(VkPhysicalDevice dev, uint32_t *n, VkQueueFamilyProperties *props)
{
    if (!props) { *n = device_case("no-families") ? 0 : 3; return; }
    memset(props,0,*n*sizeof(*props));
    props[0].queueFlags=VK_QUEUE_GRAPHICS_BIT; props[0].queueCount=1;
    if (!device_case("no-decode-family")) {
        props[1].queueFlags=VK_QUEUE_VIDEO_DECODE_BIT_KHR; props[1].queueCount=4;
        props[2].queueFlags=VK_QUEUE_VIDEO_DECODE_BIT_KHR; props[2].queueCount=8;
    }
}
static VKAPI_ATTR PFN_vkVoidFunction VKAPI_CALL test_proc(VkInstance instance,const char *name)
{
    if (survey_active && !strcmp(name,"vkGetPhysicalDeviceQueueFamilyProperties"))
        return (PFN_vkVoidFunction)test_family_props;
    return actual_proc(instance,name);
}
static void *test_sdl_proc(void)
{
    actual_proc=(PFN_vkGetInstanceProcAddr)SDL_Vulkan_GetVkGetInstanceProcAddr();
    if (device_case("loader-mismatch") || device_case("no-families") ||
        device_case("decode-families") || device_case("no-decode-family")) return (void *)test_proc;
    return (void *)actual_proc;
}
static int test_hw_create(AVBufferRef **ref, enum AVHWDeviceType type, const char *name, AVDictionary *opts, int flags)
{
    if (device_case("hwdevice")) return AVERROR(EIO);
    int rc = av_hwdevice_ctx_create(ref,type,name,opts,flags);
    if (!rc && device_case("overlapping-import")) {
        mutated_hw=((AVHWDeviceContext *)(*ref)->data)->hwctx;
        memcpy(saved_queue,mutated_hw->qf,sizeof(saved_queue));saved_count=mutated_hw->nb_qf;
        mutated_hw->nb_qf=3;
        mutated_hw->qf[0]=(AVVulkanDeviceQueueFamily){.idx=2,.num=3,.flags=VK_QUEUE_GRAPHICS_BIT|VK_QUEUE_TRANSFER_BIT};
        mutated_hw->qf[1]=(AVVulkanDeviceQueueFamily){.idx=6,.num=7,.flags=VK_QUEUE_COMPUTE_BIT};
        mutated_hw->qf[2]=(AVVulkanDeviceQueueFamily){.idx=9,.num=4,.flags=VK_QUEUE_GRAPHICS_BIT|VK_QUEUE_COMPUTE_BIT};
    }
    return rc;
}
static pl_vulkan test_import(pl_log log,const struct pl_vulkan_import_params *p)
{
    printf("import queues %u %u / %u %u / %u %u\n",p->queue_graphics.index,p->queue_graphics.count,
           p->queue_compute.index,p->queue_compute.count,p->queue_transfer.index,p->queue_transfer.count);
    if (mutated_hw) {
        memcpy(mutated_hw->qf,saved_queue,sizeof(saved_queue));mutated_hw->nb_qf=saved_count;mutated_hw=NULL;
        return NULL;
    }
    return device_case("import")?NULL:pl_vulkan_import(log,p);
}
static pl_vk_inst test_instance(pl_log log,const struct pl_vk_inst_params *p)
{
    return device_case("instance")?NULL:pl_vk_inst_create(log,p);
}
static const char **test_optional(int *n)
{
    return device_case("optional-extensions")?NULL:av_vk_get_optional_device_extensions(n);
}
static pl_vulkan test_placebo(pl_log log,const struct pl_vulkan_params *p)
{
    return device_case("create-device")?NULL:pl_vulkan_create(log,p);
}
static AVBufferRef *test_device_alloc(enum AVHWDeviceType type)
{
    if (device_case("av-device-allocation")) return NULL;
    AVBufferRef *ref=av_hwdevice_ctx_alloc(type);
    survey_active=device_case("no-families")||device_case("decode-families")||device_case("no-decode-family");
    return ref;
}
static int test_init_device(AVBufferRef *ref)
{
    survey_active=0;
    AVVulkanDeviceContext *hw=((AVHWDeviceContext *)ref->data)->hwctx;
    const AVVulkanDeviceQueueFamily *q=&hw->qf[hw->nb_qf-1];
    printf("decode queue %d %d %d\n",hw->nb_qf,q->idx,q->num);
    if (device_case("av-device-init")||device_case("decode-families")||device_case("no-decode-family")) return AVERROR(EAGAIN);
    return av_hwdevice_ctx_init(ref);
}
static SDL_bool test_surface(SDL_Window *w,VkInstance i,VkSurfaceKHR *out)
{
    return device_case("surface")?SDL_FALSE:SDL_Vulkan_CreateSurface(w,i,out);
}
static pl_swapchain test_swapchain(pl_vulkan vk,const struct pl_vulkan_swapchain_params *p)
{
    return device_case("swapchain")?NULL:pl_vulkan_create_swapchain(vk,p);
}
static pl_renderer test_renderer(pl_log log,pl_gpu gpu)
{
    return device_case("renderer")?NULL:pl_renderer_create(log,gpu);
}
static AVFrame *test_frame(void) { return device_case("output-frame")?NULL:av_frame_alloc(); }
static int resize_calls;
static bool test_resize(pl_swapchain chain,int *w,int *h)
{
    ++resize_calls;
    if (device_case("resize") && resize_calls == 2) return false;
    return pl_swapchain_resize(chain,w,h);
}
__attribute__((destructor)) static void ownership_report(void) { printf("shell releases %d\n",freed_context); }

#define av_mallocz(n) test_ctx_alloc(n)
#define av_free(ptr) test_free(ptr)
#define av_calloc(n,s) test_calloc(n,s)
#define SDL_Vulkan_GetInstanceExtensions(w,n,ext) test_extensions(w,n,ext)
#define av_dict_set(d,k,v,f) test_dict(d,k,v,f)
#define SDL_Vulkan_GetVkGetInstanceProcAddr() test_sdl_proc()
#define av_hwdevice_ctx_create(r,t,n,o,f) test_hw_create(r,t,n,o,f)
#define pl_vulkan_import(log,p) test_import(log,p)
#define pl_vk_inst_create(log,p) test_instance(log,p)
#define av_vk_get_optional_device_extensions(n) test_optional(n)
#define pl_vulkan_create(log,p) test_placebo(log,p)
#define av_hwdevice_ctx_alloc(t) test_device_alloc(t)
#define av_hwdevice_ctx_init(r) test_init_device(r)
#define SDL_Vulkan_CreateSurface(w,i,o) test_surface(w,i,o)
#define pl_vulkan_create_swapchain(vk,p) test_swapchain(vk,p)
#define pl_renderer_create(log,g) test_renderer(log,g)
#define av_frame_alloc() test_frame()
#define pl_swapchain_resize(s,w,h) test_resize(s,w,h)
