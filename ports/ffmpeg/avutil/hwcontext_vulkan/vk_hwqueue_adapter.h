/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vk_hwqueue_api.h>
#define VKQ_WORD(x) ((uint64_t)(uintptr_t)(x))
#define VKQ_PTR(type, x) ((type *)(uintptr_t)(x))
static VulkanDevicePriv *ff_vkhwq_device(uint64_t dev) { return VKQ_PTR(AVHWDeviceContext, dev)->hwctx; }

bool ff_vkhwq_row(uint64_t props, uint64_t video, uint64_t i, uint64_t *flags,
                  uint64_t *codecs, uint64_t *uses, uint64_t *count)
{
    const VkQueueFamilyProperties *f = &VKQ_PTR(VkQueueFamilyProperties2, props)[i].queueFamilyProperties;
    *flags = f->queueFlags; *uses = f->timestampValidBits; *count = f->queueCount;
    *codecs = VKQ_PTR(VkQueueFamilyVideoPropertiesKHR, video)[i].videoCodecOperations;
    return true;
}
bool ff_vkhwq_mark(uint64_t props, uint64_t i, uint64_t n)
{
    VKQ_PTR(VkQueueFamilyProperties2, props)[i].queueFamilyProperties.timestampValidBits = n; return true;
}
bool ff_vkhwq_types(uint64_t *graphics, uint64_t *compute, uint64_t *transfer, uint64_t *encode, uint64_t *decode)
{
    *graphics = VK_QUEUE_GRAPHICS_BIT; *compute = VK_QUEUE_COMPUTE_BIT; *transfer = VK_QUEUE_TRANSFER_BIT;
    *encode = VK_QUEUE_VIDEO_ENCODE_BIT_KHR; *decode = VK_QUEUE_VIDEO_DECODE_BIT_KHR; return true;
}
bool ff_vkhwq_operations(uint64_t codec, uint64_t *encode, uint64_t *decode)
{
    static const VkVideoCodecOperationFlagsKHR ops[][2] = {
        { VK_VIDEO_CODEC_OPERATION_ENCODE_H264_BIT_KHR, VK_VIDEO_CODEC_OPERATION_DECODE_H264_BIT_KHR },
        { VK_VIDEO_CODEC_OPERATION_ENCODE_H265_BIT_KHR, VK_VIDEO_CODEC_OPERATION_DECODE_H265_BIT_KHR },
        { 0,
#ifdef VK_KHR_video_decode_vp9
          VK_VIDEO_CODEC_OPERATION_DECODE_VP9_BIT_KHR
#else
          0
#endif
        },
        {
#ifdef VK_KHR_video_encode_av1
          VK_VIDEO_CODEC_OPERATION_ENCODE_AV1_BIT_KHR,
#else
          0,
#endif
          VK_VIDEO_CODEC_OPERATION_DECODE_AV1_BIT_KHR },
    };
    *encode = ops[codec][0]; *decode = ops[codec][1]; return true;
}
bool ff_vkhwq_policy(uint64_t dev, uint64_t *limit, uint64_t *nvidia)
{
    const VulkanDevicePriv *d = ff_vkhwq_device(dev);
    *limit = (uint64_t)(int64_t)d->limit_queues; *nvidia = d->dprops.driverID == VK_DRIVER_ID_NVIDIA_PROPRIETARY;
    return true;
}
bool ff_vkhwq_selected(uint64_t dev, uint64_t i, uint64_t *id, uint64_t *count, uint64_t *flags, uint64_t *codecs)
{
    const AVVulkanDeviceQueueFamily *q = &ff_vkhwq_device(dev)->p.qf[i];
    *id = q->idx; *count = q->num; *flags = q->flags; *codecs = q->video_caps; return true;
}
bool ff_vkhwq_record(uint64_t dev, uint64_t i, uint64_t id, uint64_t n, uint64_t flags, uint64_t codecs)
{
    AVVulkanDeviceQueueFamily *q = &ff_vkhwq_device(dev)->p.qf[i];
    q->idx = (int)id; q->num = (int)n; q->flags = flags; q->video_caps = codecs; return true;
}
bool ff_vkhwq_count_families(uint64_t dev, uint64_t *out)
{
    VulkanDevicePriv *p = ff_vkhwq_device(dev); uint32_t count;
    p->vkctx.vkfn.GetPhysicalDeviceQueueFamilyProperties(p->p.phys_dev, &count, NULL);
    *out = count; return true;
}
bool ff_vkhwq_allocate(uint64_t n, uint64_t kind, uint64_t *out)
{
    static const size_t sizes[] = { sizeof(VkQueueFamilyProperties2), sizeof(VkQueueFamilyVideoPropertiesKHR),
                                    sizeof(VkDeviceQueueCreateInfo), sizeof(float) };
    *out = VKQ_WORD(av_malloc_array(n, sizes[kind])); return true;
}
bool ff_vkhwq_initialize(uint64_t dev, uint64_t props, uint64_t video, uint64_t i)
{
    VkQueueFamilyVideoPropertiesKHR *v = &VKQ_PTR(VkQueueFamilyVideoPropertiesKHR, video)[i];
    *v = (VkQueueFamilyVideoPropertiesKHR){ .sType = VK_STRUCTURE_TYPE_QUEUE_FAMILY_VIDEO_PROPERTIES_KHR };
    VKQ_PTR(VkQueueFamilyProperties2, props)[i] = (VkQueueFamilyProperties2){
        .sType = VK_STRUCTURE_TYPE_QUEUE_FAMILY_PROPERTIES_2,
        .pNext = ff_vkhwq_device(dev)->vkctx.extensions & FF_VK_EXT_VIDEO_QUEUE ? v : NULL,
    }; return true;
}
bool ff_vkhwq_fetch(uint64_t dev, uint64_t props, uint64_t available, uint64_t *used)
{
    VulkanDevicePriv *p = ff_vkhwq_device(dev); uint32_t n = available;
    p->vkctx.vkfn.GetPhysicalDeviceQueueFamilyProperties2(p->p.phys_dev, &n, VKQ_PTR(VkQueueFamilyProperties2, props));
    *used = n; return true;
}
bool ff_vkhwq_log_empty(uint64_t dev)
{
    av_log(VKQ_PTR(void, dev), AV_LOG_ERROR, "Failed to get queues!\n"); return true;
}
bool ff_vkhwq_log_header(uint64_t dev)
{
    av_log(VKQ_PTR(void, dev), AV_LOG_VERBOSE, "Queue families:\n"); return true;
}
bool ff_vkhwq_log_family(uint64_t dev, uint64_t props, uint64_t i)
{
    const VkQueueFamilyProperties *f = &VKQ_PTR(VkQueueFamilyProperties2, props)[i].queueFamilyProperties;
    const VkQueueFlags caps = f->queueFlags;
    av_log(VKQ_PTR(void, dev), AV_LOG_VERBOSE, "    %i:%s%s%s%s%s%s%s%s (queues: %i)\n", (int)i,
           caps & VK_QUEUE_GRAPHICS_BIT ? " graphics" : "", caps & VK_QUEUE_COMPUTE_BIT ? " compute" : "",
           caps & VK_QUEUE_TRANSFER_BIT ? " transfer" : "", caps & VK_QUEUE_VIDEO_ENCODE_BIT_KHR ? " encode" : "",
           caps & VK_QUEUE_VIDEO_DECODE_BIT_KHR ? " decode" : "", caps & VK_QUEUE_SPARSE_BINDING_BIT ? " sparse" : "",
           caps & VK_QUEUE_OPTICAL_FLOW_BIT_NV ? " optical_flow" : "", caps & VK_QUEUE_PROTECTED_BIT ? " protected" : "",
           f->queueCount);
    return true;
}
bool ff_vkhwq_free(uint64_t raw) { av_free(VKQ_PTR(void, raw)); return true; }
bool ff_vkhwq_publish_count(uint64_t dev, uint64_t n) { ff_vkhwq_device(dev)->p.nb_qf = (int)n; return true; }
bool ff_vkhwq_set_infos(uint64_t info, uint64_t array, uint64_t n)
{
    VkDeviceCreateInfo *c = VKQ_PTR(VkDeviceCreateInfo, info);
    c->pQueueCreateInfos = VKQ_PTR(VkDeviceQueueCreateInfo, array); c->queueCreateInfoCount = n; return true;
}
bool ff_vkhwq_set_weight(uint64_t array, uint64_t i) { VKQ_PTR(float, array)[i] = 1.0F; return true; }
bool ff_vkhwq_set_info(uint64_t array, uint64_t i, uint64_t family, uint64_t n, uint64_t weights)
{
    VKQ_PTR(VkDeviceQueueCreateInfo, array)[i] = (VkDeviceQueueCreateInfo){
        .sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO, .queueFamilyIndex = family,
        .queueCount = n, .pQueuePriorities = VKQ_PTR(float, weights),
    }; return true;
}
bool ff_vkhwq_free_weights(uint64_t array, uint64_t i)
{
    av_free((void *)VKQ_PTR(VkDeviceQueueCreateInfo, array)[i].pQueuePriorities); return true;
}
FF_DISABLE_DEPRECATION_WARNINGS
bool ff_vkhwq_legacy_reset(uint64_t dev, uint64_t *enabled)
{
#if FF_API_VULKAN_FIXED_QUEUES
    AVVulkanDeviceContext *d = &ff_vkhwq_device(dev)->p;
    d->queue_family_index = d->queue_family_comp_index = d->queue_family_tx_index = -1;
    d->queue_family_encode_index = d->queue_family_decode_index = -1;
#endif
    *enabled = FF_API_VULKAN_FIXED_QUEUES; return true;
}
bool ff_vkhwq_legacy_assign(uint64_t dev, uint64_t kind, uint64_t id, uint64_t n)
{
#if FF_API_VULKAN_FIXED_QUEUES
    AVVulkanDeviceContext *d = &ff_vkhwq_device(dev)->p;
    int *index[] = { &d->queue_family_index, &d->queue_family_comp_index, &d->queue_family_tx_index,
                     &d->queue_family_encode_index, &d->queue_family_decode_index };
    int *count[] = { &d->nb_graphics_queues, &d->nb_comp_queues, &d->nb_tx_queues,
                     &d->nb_encode_queues, &d->nb_decode_queues };
    *index[kind] = (int)id; *count[kind] = (int)n;
#endif
    return true;
}
FF_ENABLE_DEPRECATION_WARNINGS
static int setup_queue_families(AVHWDeviceContext *dev, VkDeviceCreateInfo *info)
{
    uint64_t status;
    av_assert0(vive_vkhwq_setup(VKQ_WORD(dev), VKQ_WORD(info), AVERROR(ENOMEM), AVERROR_EXTERNAL, &status));
    return (int)status;
}
#undef VKQ_WORD
#undef VKQ_PTR
