/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg 8.1.1 fftools/ffplay_renderer.c. */
#include "libavutil/avassert.h"
#include <vive_ffplay_renderer.h>
#include <ffplay_renderer_abi.h>

typedef struct VkDeviceJob {
    RendererContext *ctx;
    SDL_Window *window;
    const AVDictionary *options;
    AVDictionary *device_options;
    AVBPrint text;
    const char **sdl_extensions, **optional_extensions;
    unsigned sdl_count;
    int optional_count;
    struct pl_vulkan_import_params importing;
    PFN_vkGetPhysicalDeviceQueueFamilyProperties survey;
    VkQueueFamilyProperties *properties;
    uint32_t property_count;
} VkDeviceJob;

static VkDeviceJob *vkjob(uint64_t job) { return (void *)(uintptr_t)job; }
static RendererContext *vkctx(uint64_t ctx) { return (void *)(uintptr_t)ctx; }
static const char *vktext(uint64_t pointer) { return (const char *)(uintptr_t)pointer; }
static AVHWDeviceContext *avdevice(VkDeviceJob *job) { return (void *)job->ctx->hw_device_ref->data; }

bool ffplay_vkd_option(uint64_t job, uint64_t key, uint64_t *out)
{
    static const char *const names[] = { "debug", "device", "create_by_placebo", "instance_extensions", "device_extensions" };
    const AVDictionaryEntry *entry = av_dict_get(vkjob(job)->options, names[key], NULL, 0);
    *out = entry ? (uintptr_t)entry->value : 0;
    return true;
}
bool ffplay_vkd_number(uint64_t ptr, uint64_t *enabled)
{
    return vive_play_vk_numeric_option((const uint8_t *)vktext(ptr), strlen(vktext(ptr)), enabled);
}
bool ffplay_vkd_nonempty(uint64_t ptr) { return *vktext(ptr) != 0; }
bool ffplay_vkd_start_string(uint64_t job) { av_bprint_init(&vkjob(job)->text, 0, AV_BPRINT_SIZE_AUTOMATIC); return true; }
bool ffplay_vkd_swap_extension(uint64_t *name) { *name = (uintptr_t)VK_KHR_SWAPCHAIN_EXTENSION_NAME; return true; }
bool ffplay_vkd_extension_count(uint64_t job, uint64_t device, uint64_t *count)
{
    *count = device ? (unsigned)pl_vulkan_num_recommended_extensions : vkjob(job)->sdl_count;
    return true;
}
bool ffplay_vkd_extension(uint64_t job, uint64_t device, uint64_t i, uint64_t *out)
{
    *out = (uintptr_t)(device ? pl_vulkan_recommended_extensions[i] : vkjob(job)->sdl_extensions[i]);
    return true;
}
bool ffplay_vkd_text(uint64_t job, uint64_t pointer, uint64_t separate)
{
    av_bprintf(&vkjob(job)->text, separate ? "+%s" : "%s", vktext(pointer));
    return true;
}
bool ffplay_vkd_finish_string(uint64_t job, uint64_t *status, uint64_t *address)
{
    char *list = NULL;
    *status = (int64_t)av_bprint_finalize(&vkjob(job)->text, &list);
    *address = (uintptr_t)list;
    return true;
}
bool ffplay_vkd_assign_extension(uint64_t job, uint64_t device, uint64_t list, uint64_t *status)
{
    *status = (int64_t)av_dict_set(&vkjob(job)->device_options, device ? "device_extensions" : "instance_extensions",
                                  vktext(list), AV_DICT_DONT_STRDUP_VAL);
    return true;
}
bool ffplay_vkd_create_hwdevice(uint64_t job, uint64_t name, uint64_t *status)
{
    VkDeviceJob *d = vkjob(job);
    *status = (int64_t)av_hwdevice_ctx_create(&d->ctx->hw_device_ref, AV_HWDEVICE_TYPE_VULKAN,
                                             vktext(name), d->device_options, 0);
    return true;
}
bool ffplay_vkd_free_dictionary(uint64_t job) { av_dict_free(&vkjob(job)->device_options); return true; }
bool ffplay_vkd_common_loader(uint64_t job)
{
    const AVVulkanDeviceContext *hw = avdevice(vkjob(job))->hwctx;
    return hw->get_proc_addr == SDL_Vulkan_GetVkGetInstanceProcAddr();
}
bool ffplay_vkd_wrong_loader(uint64_t job)
{
    av_log(vkjob(job)->ctx, AV_LOG_ERROR, "hwdevice and SDL use different get_proc_addr. "
           "Try -vulkan_params create_by_placebo=1\n");
    return true;
}
bool ffplay_vkd_import_fields(uint64_t job, uint64_t *count, uint64_t *graphics, uint64_t *compute, uint64_t *transfer)
{
    VkDeviceJob *d = vkjob(job);
    AVHWDeviceContext *dev = avdevice(d);
    AVVulkanDeviceContext *hw = dev->hwctx;
    d->ctx->get_proc_addr = hw->get_proc_addr; d->ctx->inst = hw->inst;
    d->importing = (struct pl_vulkan_import_params){
        .instance=hw->inst, .get_proc_addr=hw->get_proc_addr, .phys_device=hw->phys_dev,
        .device=hw->act_dev, .extensions=hw->enabled_dev_extensions, .num_extensions=hw->nb_enabled_dev_extensions,
        .features=&hw->device_features, .lock_queue=hwctx_lock_queue, .unlock_queue=hwctx_unlock_queue,
        .queue_ctx=dev, .queue_graphics.index=VK_QUEUE_FAMILY_IGNORED,
        .queue_compute.index=VK_QUEUE_FAMILY_IGNORED, .queue_transfer.index=VK_QUEUE_FAMILY_IGNORED,
    };
    *count = hw->nb_qf; *graphics = VK_QUEUE_GRAPHICS_BIT;
    *compute = VK_QUEUE_COMPUTE_BIT; *transfer = VK_QUEUE_TRANSFER_BIT;
    return true;
}
bool ffplay_vkd_av_family(uint64_t job, uint64_t i, uint64_t *flags, uint64_t *index, uint64_t *count)
{
    const AVVulkanDeviceContext *hw = avdevice(vkjob(job))->hwctx;
    const AVVulkanDeviceQueueFamily *f = &hw->qf[i];
    *flags = f->flags; *index = f->idx; *count = f->num;
    return true;
}
bool ffplay_vkd_import_queue(uint64_t job, uint64_t role, uint64_t index, uint64_t count)
{
    struct pl_vulkan_import_params *p = &vkjob(job)->importing;
    struct pl_vulkan_queue *queues[] = { &p->queue_graphics, &p->queue_compute, &p->queue_transfer };
    queues[role]->index = (uint32_t)index; queues[role]->count = (uint32_t)count;
    return true;
}
bool ffplay_vkd_import_vulkan(uint64_t job)
{
    VkDeviceJob *d = vkjob(job);
    d->ctx->placebo_vulkan = pl_vulkan_import(d->ctx->vk_log, &d->importing);
    return d->ctx->placebo_vulkan != NULL;
}
bool ffplay_vkd_start_instance(uint64_t job, uint64_t debug)
{
    VkDeviceJob *d = vkjob(job);
    RendererContext *c = d->ctx;
    c->get_proc_addr = SDL_Vulkan_GetVkGetInstanceProcAddr();
    c->placebo_instance = pl_vk_inst_create(c->vk_log, pl_vk_inst_params(.get_proc_addr=c->get_proc_addr,
                                    .debug=!!debug, .extensions=d->sdl_extensions, .num_extensions=d->sdl_count));
    return c->placebo_instance != NULL;
}
bool ffplay_vkd_instance_handles(uint64_t job)
{
    RendererContext *c = vkjob(job)->ctx;
    c->inst = c->placebo_instance->instance;
    return true;
}
bool ffplay_vkd_optional_extensions(uint64_t job)
{
    VkDeviceJob *d = vkjob(job);
    d->optional_extensions = av_vk_get_optional_device_extensions(&d->optional_count);
    return d->optional_extensions != NULL;
}
bool ffplay_vkd_create_placebo(uint64_t job, uint64_t name)
{
    VkDeviceJob *d = vkjob(job); RendererContext *c = d->ctx;
    c->placebo_vulkan = pl_vulkan_create(c->vk_log, pl_vulkan_params(.instance=c->placebo_instance->instance,
                        .get_proc_addr=c->placebo_instance->get_proc_addr, .surface=c->vk_surface,
                        .allow_software=false, .opt_extensions=d->optional_extensions, .num_opt_extensions=d->optional_count,
                        .extra_queues=VK_QUEUE_VIDEO_DECODE_BIT_KHR, .device_name=vktext(name)));
    return c->placebo_vulkan != NULL;
}
bool ffplay_vkd_release_extensions(uint64_t job) { av_freep(&vkjob(job)->optional_extensions); return true; }
bool ffplay_vkd_new_hwdevice(uint64_t job)
{
    RendererContext *c = vkjob(job)->ctx;
    c->hw_device_ref = av_hwdevice_ctx_alloc(AV_HWDEVICE_TYPE_VULKAN);
    return c->hw_device_ref != NULL;
}
bool ffplay_vkd_export_fields(uint64_t job)
{
    VkDeviceJob *d = vkjob(job); RendererContext *c = d->ctx;
    AVHWDeviceContext *dev = avdevice(d); AVVulkanDeviceContext *hw = dev->hwctx;
    dev->user_opaque = c;
#if FF_API_VULKAN_SYNC_QUEUES
FF_DISABLE_DEPRECATION_WARNINGS
    hw->lock_queue = placebo_lock_queue; hw->unlock_queue = placebo_unlock_queue;
FF_ENABLE_DEPRECATION_WARNINGS
#endif
    hw->get_proc_addr = c->placebo_instance->get_proc_addr;
    hw->inst = c->placebo_instance->instance; hw->phys_dev = c->placebo_vulkan->phys_device;
    hw->act_dev = c->placebo_vulkan->device; hw->device_features = *c->placebo_vulkan->features;
    hw->enabled_inst_extensions = c->placebo_instance->extensions;
    hw->nb_enabled_inst_extensions = c->placebo_instance->num_extensions;
    hw->enabled_dev_extensions = c->placebo_vulkan->extensions;
    hw->nb_enabled_dev_extensions = c->placebo_vulkan->num_extensions;
    return true;
}
bool ffplay_vkd_export_queue(uint64_t job, uint64_t role, uint64_t slot)
{
    VkDeviceJob *d = vkjob(job); pl_vulkan vk = d->ctx->placebo_vulkan;
    const struct pl_vulkan_queue *queues[] = { &vk->queue_graphics, &vk->queue_compute, &vk->queue_transfer };
    const VkQueueFlags flags[] = { VK_QUEUE_GRAPHICS_BIT, VK_QUEUE_COMPUTE_BIT, VK_QUEUE_TRANSFER_BIT };
    AVVulkanDeviceContext *hw = avdevice(d)->hwctx;
    hw->qf[slot] = (AVVulkanDeviceQueueFamily){ .idx=queues[role]->index, .num=queues[role]->count, .flags=flags[role] };
    return true;
}
bool ffplay_vkd_survey(uint64_t job, uint64_t *count, uint64_t *decode)
{
    VkDeviceJob *d = vkjob(job); RendererContext *c = d->ctx;
    d->survey = (PFN_vkGetPhysicalDeviceQueueFamilyProperties)c->get_proc_addr(c->placebo_instance->instance,
                                                                               "vkGetPhysicalDeviceQueueFamilyProperties");
    d->survey(c->placebo_vulkan->phys_device, &d->property_count, NULL);
    *count = d->property_count; *decode = VK_QUEUE_VIDEO_DECODE_BIT_KHR;
    return true;
}
bool ffplay_vkd_allocate_survey(uint64_t job, uint64_t count)
{
    VkDeviceJob *d = vkjob(job);
    d->properties = av_calloc((size_t)count, sizeof(*d->properties));
    return d->properties != NULL;
}
bool ffplay_vkd_read_survey(uint64_t job, uint64_t *count)
{
    VkDeviceJob *d = vkjob(job);
    d->survey(d->ctx->placebo_vulkan->phys_device, &d->property_count, d->properties);
    *count = d->property_count;
    return true;
}
bool ffplay_vkd_gpu_family(uint64_t job, uint64_t index, uint64_t *flags, uint64_t *count)
{
    const VkQueueFamilyProperties *f = &vkjob(job)->properties[index];
    *flags = f->queueFlags; *count = f->queueCount;
    return true;
}
bool ffplay_vkd_free_survey(uint64_t job) { av_freep(&vkjob(job)->properties); return true; }
bool ffplay_vkd_decode_family(uint64_t job, uint64_t slot, uint64_t index, uint64_t count)
{
    AVVulkanDeviceContext *hw = avdevice(vkjob(job))->hwctx;
    hw->qf[slot] = (AVVulkanDeviceQueueFamily){ .idx=(int)index, .num=(int)count, .flags=VK_QUEUE_VIDEO_DECODE_BIT_KHR };
    return true;
}
bool ffplay_vkd_init_hwdevice(uint64_t job, uint64_t families, uint64_t *status)
{
    VkDeviceJob *d = vkjob(job); AVVulkanDeviceContext *hw = avdevice(d)->hwctx;
    hw->nb_qf = (int)families;
    *status = (int64_t)av_hwdevice_ctx_init(d->ctx->hw_device_ref);
    return true;
}
bool ffplay_vkd_make_log(uint64_t job)
{
    RendererContext *c = vkjob(job)->ctx;
    struct pl_log_params params = { .log_cb=vk_log_cb, .log_level=PL_LOG_DEBUG, .log_priv=c };
    c->vk_log = pl_log_create(PL_API_VER, &params);
    return true;
}
bool ffplay_vkd_count_sdl(uint64_t job, uint64_t *count)
{
    VkDeviceJob *d = vkjob(job);
    if (!SDL_Vulkan_GetInstanceExtensions(d->window, &d->sdl_count, NULL)) return false;
    *count = d->sdl_count;
    return true;
}
bool ffplay_vkd_extension_error(void)
{
    av_log(NULL, AV_LOG_FATAL, "Failed to get vulkan extensions: %s\n", SDL_GetError());
    return true;
}
bool ffplay_vkd_allocate_sdl(uint64_t job, uint64_t count)
{
    VkDeviceJob *d = vkjob(job);
    d->sdl_extensions = av_calloc((size_t)count, sizeof(*d->sdl_extensions));
    return d->sdl_extensions != NULL;
}
bool ffplay_vkd_read_sdl(uint64_t job)
{
    VkDeviceJob *d = vkjob(job);
    SDL_Vulkan_GetInstanceExtensions(d->window, &d->sdl_count, d->sdl_extensions);
    return true;
}
bool ffplay_vkd_release_sdl(uint64_t job) { av_freep(&vkjob(job)->sdl_extensions); return true; }
bool ffplay_vkd_make_surface(uint64_t job)
{
    VkDeviceJob *d = vkjob(job);
    return SDL_Vulkan_CreateSurface(d->window, d->ctx->inst, &d->ctx->vk_surface);
}
bool ffplay_vkd_make_swapchain(uint64_t job)
{
    RendererContext *c = vkjob(job)->ctx;
    c->swapchain = pl_vulkan_create_swapchain(c->placebo_vulkan,
                       pl_vulkan_swapchain_params(.surface=c->vk_surface, .present_mode=VK_PRESENT_MODE_FIFO_KHR));
    return c->swapchain != NULL;
}
bool ffplay_vkd_initial_size(uint64_t job)
{
    VkDeviceJob *d = vkjob(job); int width, height;
    SDL_Vulkan_GetDrawableSize(d->window, &width, &height);
    pl_swapchain_resize(d->ctx->swapchain, &width, &height);
    return true;
}
bool ffplay_vkd_make_renderer(uint64_t job)
{
    RendererContext *c = vkjob(job)->ctx;
    c->renderer = pl_renderer_create(c->vk_log, c->placebo_vulkan->gpu);
    return c->renderer != NULL;
}
bool ffplay_vkd_make_frame(uint64_t job)
{
    RendererContext *c = vkjob(job)->ctx;
    c->vk_frame = av_frame_alloc();
    return c->vk_frame != NULL;
}

bool ffplay_vkd_free_frame(uint64_t ctx) { av_frame_free(&vkctx(ctx)->vk_frame); return true; }
bool ffplay_vkd_free_formats(uint64_t ctx) { av_freep(&vkctx(ctx)->transfer_formats); return true; }
bool ffplay_vkd_free_constraints(uint64_t ctx) { av_hwframe_constraints_free(&vkctx(ctx)->constraints); return true; }
bool ffplay_vkd_free_pool(uint64_t ctx) { av_buffer_unref(&vkctx(ctx)->hw_frame_ref); return true; }
bool ffplay_vkd_vulkan(uint64_t ctx, uint64_t *count)
{
    *count = FF_ARRAY_ELEMS(vkctx(ctx)->tex);
    return vkctx(ctx)->placebo_vulkan != NULL;
}
bool ffplay_vkd_free_texture(uint64_t ctx, uint64_t i)
{
    RendererContext *c = vkctx(ctx);
    pl_tex_destroy(c->placebo_vulkan->gpu, &c->tex[i]);
    return true;
}
bool ffplay_vkd_free_renderer(uint64_t ctx) { pl_renderer_destroy(&vkctx(ctx)->renderer); return true; }
bool ffplay_vkd_free_swapchain(uint64_t ctx) { pl_swapchain_destroy(&vkctx(ctx)->swapchain); return true; }
bool ffplay_vkd_free_vulkan(uint64_t ctx) { pl_vulkan_destroy(&vkctx(ctx)->placebo_vulkan); return true; }
bool ffplay_vkd_surface(uint64_t ctx) { return vkctx(ctx)->vk_surface != VK_NULL_HANDLE; }
bool ffplay_vkd_free_surface(uint64_t ctx)
{
    RendererContext *c = vkctx(ctx);
    PFN_vkDestroySurfaceKHR release = (PFN_vkDestroySurfaceKHR)c->get_proc_addr(c->inst, "vkDestroySurfaceKHR");
    release(c->inst, c->vk_surface, NULL); c->vk_surface = VK_NULL_HANDLE;
    return true;
}
bool ffplay_vkd_free_device(uint64_t ctx) { av_buffer_unref(&vkctx(ctx)->hw_device_ref); return true; }
bool ffplay_vkd_free_instance(uint64_t ctx) { pl_vk_inst_destroy(&vkctx(ctx)->placebo_instance); return true; }
bool ffplay_vkd_free_log(uint64_t ctx) { pl_log_destroy(&vkctx(ctx)->vk_log); return true; }
bool ffplay_vkd_free_context(uint64_t ctx) { av_free(vkctx(ctx)); return true; }

static int create(VkRenderer *r, SDL_Window *window, AVDictionary *options)
{
    VkDeviceJob job = { .ctx=(RendererContext *)r, .window=window, .options=options };
    uint64_t status;
    av_assert0(vive_play_vk_create((uintptr_t)&job, (int64_t)AVERROR_EXTERNAL, (int64_t)AVERROR(ENOMEM),
                                   (int64_t)AVERROR_PATCHWELCOME, &status));
    return (int)status;
}
static void destroy(VkRenderer *renderer) { av_assert0(vive_play_vk_destroy((uintptr_t)renderer)); }
