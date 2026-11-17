/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vk_hwopen_api.h>
typedef struct FFVKHWOpen {
    AVHWDeviceContext *ctx;
    VulkanDevicePriv *p;
    VulkanDeviceSelection *select;
    AVDictionary *opts;
    enum FFVulkanDebugMode debug;
    VulkanDeviceFeatures supported;
    VkDeviceCreateInfo info;
} FFVKHWOpen;
static FFVKHWOpen *ff_vkhwo_job(uint64_t key) { return (FFVKHWOpen *)(uintptr_t)key; }
bool ff_vkhwo_text(uint64_t name, uint64_t *populated)
{
    *populated=*(const uint8_t *)(uintptr_t)name != 0; return true;
}
bool ff_vkhwo_decimal(uint64_t name, uint64_t *value, uint64_t *consumed)
{
    const char *s=(const char *)(uintptr_t)name; char *after;
    *value=(int64_t)(int)strtol(s,&after,10); *consumed=after != s; return true;
}
bool ff_vkhwo_index(uint64_t key, uint64_t value)
{
    ff_vkhwo_job(key)->select->index=(int)value; return true;
}
bool ff_vkhwo_name(uint64_t key, uint64_t text)
{
    ff_vkhwo_job(key)->select->name=(const char *)(uintptr_t)text; return true;
}
bool ff_vkhwo_instance(uint64_t key, uint64_t *status)
{
    FFVKHWOpen *j=ff_vkhwo_job(key); *status=(int64_t)create_instance(j->ctx,j->opts,&j->debug); return true;
}
bool ff_vkhwo_select(uint64_t key, uint64_t *status)
{
    FFVKHWOpen *j=ff_vkhwo_job(key); *status=(int64_t)find_device(j->ctx,j->select); return true;
}
bool ff_vkhwo_memory(uint64_t key)
{
    VulkanDevicePriv *p=ff_vkhwo_job(key)->p;
    p->vkctx.vkfn.GetPhysicalDeviceMemoryProperties(p->p.phys_dev,&p->mprops); return true;
}
bool ff_vkhwo_extensions(uint64_t key, uint64_t *status)
{
    FFVKHWOpen *j=ff_vkhwo_job(key);
    *status=(int64_t)check_extensions(j->ctx,1,j->opts,&j->info.ppEnabledExtensionNames,
                                     &j->info.enabledExtensionCount,j->debug); return true;
}
bool ff_vkhwo_features(uint64_t key, uint64_t supported)
{
    FFVKHWOpen *j=ff_vkhwo_job(key);
    device_features_init(j->ctx,supported ? &j->supported : &j->p->feats); return true;
}
bool ff_vkhwo_inspect_features(uint64_t key)
{
    FFVKHWOpen *j=ff_vkhwo_job(key);
    j->p->vkctx.vkfn.GetPhysicalDeviceFeatures2(j->p->p.phys_dev,&j->supported.device); return true;
}
bool ff_vkhwo_take_features(uint64_t key)
{
    FFVKHWOpen *j=ff_vkhwo_job(key);
    device_features_copy_needed(&j->p->feats,&j->supported);
    j->info.pNext=j->p->feats.device.pNext; j->info.pEnabledFeatures=&j->p->feats.device.features; return true;
}
bool ff_vkhwo_option(uint64_t key, const uint8_t *name, size_t length, uint64_t *present, uint64_t *value)
{
    const AVDictionaryEntry *e=av_dict_get(ff_vkhwo_job(key)->opts,(const char *)name,NULL,0);
    *present=!!e; *value=e ? (uint64_t)(int64_t)(int)strtol(e->value,NULL,10) : 0; return true;
}
bool ff_vkhwo_set_limit(uint64_t key, uint64_t value) { ff_vkhwo_job(key)->p->limit_queues=(int)value; return true; }
bool ff_vkhwo_set_linear(uint64_t key, uint64_t value) { ff_vkhwo_job(key)->p->use_linear_images=(int)value; return true; }
bool ff_vkhwo_set_multiplane(uint64_t key, uint64_t value) { ff_vkhwo_job(key)->p->disable_multiplane=(int)value; return true; }
bool ff_vkhwo_set_avoid(uint64_t key, uint64_t value) { ff_vkhwo_job(key)->p->avoid_host_import=(int)value; return true; }
bool ff_vkhwo_nvidia(uint64_t key, uint64_t *enabled)
{
    *enabled=ff_vkhwo_job(key)->p->dprops.driverID==VK_DRIVER_ID_NVIDIA_PROPRIETARY; return true;
}
bool ff_vkhwo_queues(uint64_t key, uint64_t *status)
{
    FFVKHWOpen *j=ff_vkhwo_job(key); *status=(int64_t)setup_queue_families(j->ctx,&j->info); return true;
}
bool ff_vkhwo_create(uint64_t key, uint64_t *status)
{
    FFVKHWOpen *j=ff_vkhwo_job(key); AVVulkanDeviceContext *vk=&j->p->p;
    *status=(int64_t)j->p->vkctx.vkfn.CreateDevice(vk->phys_dev,&j->info,vk->alloc,&vk->act_dev); return true;
}
bool ff_vkhwo_queue_count(uint64_t key, uint64_t *n)
{
    *n=ff_vkhwo_job(key)->info.queueCreateInfoCount; return true;
}
bool ff_vkhwo_free_priority(uint64_t key, uint64_t i)
{
    av_free((void *)ff_vkhwo_job(key)->info.pQueueCreateInfos[i].pQueuePriorities); return true;
}
bool ff_vkhwo_free_queues(uint64_t key)
{
    av_free((void *)ff_vkhwo_job(key)->info.pQueueCreateInfos); return true;
}
bool ff_vkhwo_free_extensions(uint64_t key)
{
    FFVKHWOpen *j=ff_vkhwo_job(key);
    RELEASE_PROPS(j->info.ppEnabledExtensionNames,j->info.enabledExtensionCount);
    return true;
}
bool ff_vkhwo_log_create(uint64_t key, uint64_t status)
{
    av_log(ff_vkhwo_job(key)->ctx,AV_LOG_ERROR,"Device creation failure: %s\n",ff_vk_ret2str((VkResult)status));
    return true;
}
bool ff_vkhwo_publish(uint64_t key)
{
    FFVKHWOpen *j=ff_vkhwo_job(key); AVVulkanDeviceContext *vk=&j->p->p;
    vk->device_features=j->p->feats.device;
    vk->enabled_dev_extensions=j->info.ppEnabledExtensionNames; vk->nb_enabled_dev_extensions=j->info.enabledExtensionCount;
    j->ctx->free=vulkan_device_free; return true;
}
static int ff_vkhwo_open_device(AVHWDeviceContext *ctx,VulkanDeviceSelection *select,const char *requested,
                               int disable_multiplane,AVDictionary *opts)
{
    FFVKHWOpen j={ .ctx=ctx,.p=ctx->hwctx,.select=select,.opts=opts,.debug=FF_VULKAN_DEBUG_NONE,
                   .info={.sType=VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO} };
    uint64_t status;
    av_assert0(vive_vkhwo_open((uintptr_t)&j,(uintptr_t)requested,(int64_t)disable_multiplane,AVERROR_EXTERNAL,&status));
    return (int)status;
}
static int vulkan_device_create_internal(AVHWDeviceContext *ctx,VulkanDeviceSelection *select,
                                         int disable_multiplane,AVDictionary *opts,int flags)
{
    return ff_vkhwo_open_device(ctx,select,NULL,disable_multiplane,opts);
}
static int vulkan_device_create(AVHWDeviceContext *ctx,const char *requested,AVDictionary *opts,int flags)
{
    VulkanDeviceSelection select={0};
    return ff_vkhwo_open_device(ctx,&select,requested,0,opts);
}
