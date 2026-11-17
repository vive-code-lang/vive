/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vk_ds_api.h>

#define DS_WORD(p) ((uint64_t)(uintptr_t)(p))
#define DS_PTR(type, p) ((type *)(uintptr_t)(p))

static VulkanDevicePriv *ds_device(uint64_t device)
{
    return DS_PTR(AVHWDeviceContext, device)->hwctx;
}

bool ff_vkds_extension_list(uint64_t device, uint64_t kind, uint64_t *names, uint64_t *count)
{
    AVVulkanDeviceContext *p = &ds_device(device)->p;
    *names = kind ? DS_WORD(p->enabled_dev_extensions) : DS_WORD(p->enabled_inst_extensions);
    *count = kind ? p->nb_enabled_dev_extensions : p->nb_enabled_inst_extensions;
    return true;
}

bool ff_vkds_name_at(uint64_t names, uint64_t index, uint64_t *name)
{
    *name = DS_WORD(DS_PTR(const char *const, names)[index]);
    return true;
}

bool ff_vkds_optional_count(uint64_t *n)
{
    *n = FF_ARRAY_ELEMS(optional_device_exts);
    return true;
}

bool ff_vkds_match_name(uint64_t name, uint64_t j, uint64_t *flag)
{
    const VulkanOptExtension *ext = &optional_device_exts[j];
    *flag = !strcmp(DS_PTR(const char, name), ext->name) ? ext->flag : 0;
    return true;
}

bool ff_vkds_add_extensions(uint64_t device, uint64_t flags)
{
    ds_device(device)->vkctx.extensions |= flags;
    return true;
}

bool ff_vkds_load_functions(uint64_t device, uint64_t *err)
{
    VulkanDevicePriv *p = ds_device(device);
    *err = (int64_t)ff_vk_load_functions(DS_PTR(AVHWDeviceContext, device),
                                         &p->vkctx.vkfn, p->vkctx.extensions, 1, 1);
    return true;
}

bool ff_vkds_log_loader(uint64_t device)
{
    av_log(DS_PTR(void, device), AV_LOG_ERROR, "Unable to load functions!\n");
    return true;
}

bool ff_vkds_properties(uint64_t device, uint64_t *external_host)
{
    VulkanDevicePriv *p = ds_device(device);
    AVHWDeviceContext *ctx = DS_PTR(AVHWDeviceContext, device);
    p->props.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2;
    p->props.pNext = &p->hprops;
    p->hprops.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_EXTERNAL_MEMORY_HOST_PROPERTIES_EXT;
    p->hprops.pNext = &p->dprops;
    p->dprops.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DRIVER_PROPERTIES;
    p->vkctx.vkfn.GetPhysicalDeviceProperties2(p->p.phys_dev, &p->props);
    av_log(ctx, AV_LOG_VERBOSE, "Using device: %s\n", p->props.properties.deviceName);
    av_log(ctx, AV_LOG_VERBOSE, "Alignments:\n");
    av_log(ctx, AV_LOG_VERBOSE, "    optimalBufferCopyRowPitchAlignment: %"PRIu64"\n",
           p->props.properties.limits.optimalBufferCopyRowPitchAlignment);
    av_log(ctx, AV_LOG_VERBOSE, "    minMemoryMapAlignment:              %zu\n",
           p->props.properties.limits.minMemoryMapAlignment);
    av_log(ctx, AV_LOG_VERBOSE, "    nonCoherentAtomSize:                %"PRIu64"\n",
           p->props.properties.limits.nonCoherentAtomSize);
    *external_host = p->vkctx.extensions & FF_VK_EXT_EXTERNAL_HOST_MEMORY;
    return true;
}

bool ff_vkds_log_host_alignment(uint64_t device)
{
    av_log(DS_PTR(void, device), AV_LOG_VERBOSE, "    minImportedHostPointerAlignment:    %"PRIu64"\n",
           ds_device(device)->hprops.minImportedHostPointerAlignment);
    return true;
}

bool ff_vkds_semaphore(uint64_t device)
{
    VulkanDevicePriv *p = ds_device(device);
    const VkPhysicalDeviceExternalSemaphoreInfo request = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_EXTERNAL_SEMAPHORE_INFO,
#ifdef _WIN32
        .handleType = IsWindows8OrGreater() ? VK_EXTERNAL_SEMAPHORE_HANDLE_TYPE_OPAQUE_WIN32_BIT
                                            : VK_EXTERNAL_SEMAPHORE_HANDLE_TYPE_OPAQUE_WIN32_KMT_BIT,
#else
        .handleType = VK_EXTERNAL_SEMAPHORE_HANDLE_TYPE_OPAQUE_FD_BIT,
#endif
    };
    p->ext_sem_props_opaque.sType = VK_STRUCTURE_TYPE_EXTERNAL_SEMAPHORE_PROPERTIES;
    p->vkctx.vkfn.GetPhysicalDeviceExternalSemaphoreProperties(p->p.phys_dev, &request,
                                                              &p->ext_sem_props_opaque);
    return true;
}

/* The pointer table and per-family initialized mutex counts share one allocation.
 * The counts survive partial initialization until FFmpeg calls device_uninit. */
static uint32_t *ds_mutex_counts(VulkanDevicePriv *p)
{
    return (uint32_t *)(p->qf_mutex + p->nb_tot_qfs);
}

bool ff_vkds_lock_table(uint64_t device, uint64_t n, uint64_t *out)
{
    VulkanDevicePriv *p = ds_device(device);
    p->qf_mutex = av_calloc(n, sizeof(*p->qf_mutex) + sizeof(uint32_t));
    p->nb_tot_qfs = p->qf_mutex ? n : 0;
    *out = DS_WORD(p->qf_mutex);
    return true;
}

bool ff_vkds_lock_row(uint64_t device, uint64_t i, uint64_t n, uint64_t *out)
{
    VulkanDevicePriv *p = ds_device(device);
    p->qf_mutex[i] = av_calloc(n, sizeof(**p->qf_mutex));
    *out = DS_WORD(p->qf_mutex[i]);
    return true;
}

bool ff_vkds_init_mutex(uint64_t device, uint64_t i, uint64_t j, uint64_t *err)
{
    *err = pthread_mutex_init(&ds_device(device)->qf_mutex[i][j], NULL);
    return true;
}

bool ff_vkds_remember(uint64_t device, uint64_t i, uint64_t n)
{
    ds_mutex_counts(ds_device(device))[i] = n;
    return true;
}

bool ff_vkds_log_mutex(uint64_t device, uint64_t err)
{
    av_log(DS_PTR(void, device), AV_LOG_ERROR, "pthread_mutex_init failed : %s\n", av_err2str((int)err));
    return true;
}

bool ff_vkds_lock_counts(uint64_t device, uint64_t *n)
{
    *n = ds_device(device)->nb_tot_qfs;
    return true;
}

bool ff_vkds_initialized(uint64_t device, uint64_t i, uint64_t *count)
{
    *count = ds_mutex_counts(ds_device(device))[i];
    return true;
}

bool ff_vkds_destroy_mutex(uint64_t device, uint64_t i, uint64_t j)
{
    pthread_mutex_destroy(&ds_device(device)->qf_mutex[i][j]);
    return true;
}

bool ff_vkds_free_row(uint64_t device, uint64_t i)
{
    av_freep(&ds_device(device)->qf_mutex[i]);
    return true;
}

bool ff_vkds_free_table(uint64_t device)
{
    VulkanDevicePriv *p = ds_device(device);
    av_freep(&p->qf_mutex);
    p->nb_tot_qfs = 0;
    return true;
}

bool ff_vkds_detach(uint64_t device)
{
    ff_vk_uninit(&ds_device(device)->vkctx);
    return true;
}

bool ff_vkds_lock(uint64_t device, uint64_t i, uint64_t j)
{
    pthread_mutex_lock(&ds_device(device)->qf_mutex[i][j]);
    return true;
}

bool ff_vkds_unlock(uint64_t device, uint64_t i, uint64_t j)
{
    pthread_mutex_unlock(&ds_device(device)->qf_mutex[i][j]);
    return true;
}

static void lock_queue(AVHWDeviceContext *, uint32_t, uint32_t);
static void unlock_queue(AVHWDeviceContext *, uint32_t, uint32_t);

bool ff_vkds_selected_count(uint64_t device, uint64_t *n)
{
    *n = ds_device(device)->p.nb_qf;
    return true;
}

FF_DISABLE_DEPRECATION_WARNINGS
bool ff_vkds_legacy_state(uint64_t device, uint64_t kind, uint64_t *id, uint64_t *n)
{
#if FF_API_VULKAN_FIXED_QUEUES
    const AVVulkanDeviceContext *d = &ds_device(device)->p;
    const int idx[] = { d->queue_family_index, d->queue_family_comp_index, d->queue_family_tx_index,
                        d->queue_family_decode_index, d->queue_family_encode_index };
    const int count[] = { d->nb_graphics_queues, d->nb_comp_queues, d->nb_tx_queues,
                          d->nb_decode_queues, d->nb_encode_queues };
    *id = (int64_t)idx[kind];
    *n = (int64_t)count[kind];
#endif
    return true;
}

bool ff_vkds_log_legacy(uint64_t device, uint64_t event, uint64_t kind, uint64_t id,
                        uint64_t count, uint64_t mask)
{
    static const char *const roles[] = { "graphics", "compute", "upload", "decode", "encode" };
    AVHWDeviceContext *ctx = DS_PTR(AVHWDeviceContext, device);
    switch (event) {
    case 0:
        av_log(ctx, AV_LOG_ERROR, "%s queue family is required, but marked as missing in the context!\n", roles[kind]);
        break;
    case 1:
        av_log(ctx, AV_LOG_ERROR, "Invalid %s family index %i (device has %i families)!\n",
               roles[kind], (int)id, (int)count);
        break;
    case 2:
        av_log(ctx, AV_LOG_VERBOSE, "Using queue family %i (queues: %i) for%s%s%s%s%s\n",
               (int)id, (int)count, mask & 1 ? " graphics" : "", mask & 2 ? " compute" : "",
               mask & 4 ? " transfers" : "", mask & 16 ? " encode" : "", mask & 8 ? " decode" : "");
        break;
    }
    return true;
}

bool ff_vkds_image_family(uint64_t device, uint64_t i, uint64_t id)
{
    ds_device(device)->img_qfs[i] = id;
    return true;
}

bool ff_vkds_image_count(uint64_t device, uint64_t count)
{
    ds_device(device)->nb_img_qfs = count;
    return true;
}

bool ff_vkds_sync_callbacks(uint64_t device, uint64_t *lock_set, uint64_t *unlock_set)
{
#if FF_API_VULKAN_SYNC_QUEUES
    *lock_set = !!ds_device(device)->p.lock_queue;
    *unlock_set = !!ds_device(device)->p.unlock_queue;
#endif
    return true;
}

bool ff_vkds_set_lock(uint64_t device)
{
#if FF_API_VULKAN_SYNC_QUEUES
    ds_device(device)->p.lock_queue = lock_queue;
#endif
    return true;
}

bool ff_vkds_set_unlock(uint64_t device)
{
#if FF_API_VULKAN_SYNC_QUEUES
    ds_device(device)->p.unlock_queue = unlock_queue;
#endif
    return true;
}
FF_ENABLE_DEPRECATION_WARNINGS

bool ff_vkds_memory_props(uint64_t device)
{
    VulkanDevicePriv *p = ds_device(device);
    p->vkctx.vkfn.GetPhysicalDeviceMemoryProperties(p->p.phys_dev, &p->mprops);
    return true;
}

bool ff_vkds_attach(uint64_t device)
{
    VulkanDevicePriv *p = ds_device(device);
    p->vkctx.device = DS_PTR(AVHWDeviceContext, device);
    p->vkctx.hwctx = &p->p;
    return true;
}

bool ff_vkds_load_props(uint64_t device)
{
    ff_vk_load_props(&ds_device(device)->vkctx);
    return true;
}

bool ff_vkds_find_queue(uint64_t device, uint64_t flag, uint64_t kind)
{
    VulkanDevicePriv *p = ds_device(device);
    AVVulkanDeviceQueueFamily **slot[] = { &p->compute_qf, &p->transfer_qf };
    *slot[kind] = ff_vk_qf_find(&p->vkctx, flag, 0);
    return true;
}

bool ff_vkds_handles(uint64_t device, uint64_t *logical, uint64_t *debug,
                     uint64_t *instance, uint64_t *library)
{
    VulkanDevicePriv *p = ds_device(device);
    *logical = !!p->p.act_dev;
    *debug = !!p->debug_ctx;
    *instance = !!p->p.inst;
    *library = !!p->libvulkan;
    return true;
}

bool ff_vkds_destroy_device(uint64_t device)
{
    VulkanDevicePriv *p = ds_device(device);
    p->vkctx.vkfn.DestroyDevice(p->p.act_dev, p->p.alloc);
    return true;
}

bool ff_vkds_destroy_debug(uint64_t device)
{
    VulkanDevicePriv *p = ds_device(device);
    p->vkctx.vkfn.DestroyDebugUtilsMessengerEXT(p->p.inst, p->debug_ctx, p->p.alloc);
    return true;
}

bool ff_vkds_destroy_instance(uint64_t device)
{
    VulkanDevicePriv *p = ds_device(device);
    p->vkctx.vkfn.DestroyInstance(p->p.inst, p->p.alloc);
    return true;
}

bool ff_vkds_close_library(uint64_t device)
{
    dlclose(ds_device(device)->libvulkan);
    return true;
}
