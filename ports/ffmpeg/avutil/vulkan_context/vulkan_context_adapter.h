/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vulkan_context.h"
#define VKC_PTR(word) ((void *)(uintptr_t)(word))
#define VKC_WORD(ptr) ((uint64_t)(uintptr_t)(ptr))
#define VKC_CTX(word) ((FFVulkanContext *)(uintptr_t)(word))
#define VKC_COUNT(array) (sizeof(array) / sizeof((array)[0]))
#define VKC_BYTE(x, n) ((uint8_t)((uint64_t)(x) >> (n)))
#define VKC_BE(x) VKC_BYTE(x,56), VKC_BYTE(x,48), VKC_BYTE(x,40), VKC_BYTE(x,32), \
                  VKC_BYTE(x,24), VKC_BYTE(x,16), VKC_BYTE(x,8), VKC_BYTE(x,0)
typedef struct VkCNode {
    size_t offset;
    FFVulkanExtensions extension;
    VkStructureType tag;
} VkCNode;
#include <vkc_catalog.h>

static const VkCNode *vkc_nodes(uint64_t group) { return group ? vkc_features : vkc_properties; }
static const AVClass vkc_class = {
    .class_name = "vk", .version = LIBAVUTIL_VERSION_INT,
    .parent_log_context_offset = offsetof(FFVulkanContext, log_parent),
};

const char *ff_vk_ret2str(VkResult code)
{
    uint64_t row;
    av_assert0(vive_vkc_status(vkc_codes, sizeof(vkc_codes), (int64_t)code, &row));
    return vkc_labels[row];
}
VkImageUsageFlags ff_vk_map_feats_to_usage(VkFormatFeatureFlagBits2 features)
{
    uint64_t result;
    av_assert0(vive_vkc_flags(vkc_bits, sizeof(vkc_bits), features, 0, &result)); return result;
}
VkFormatFeatureFlagBits2 ff_vk_map_usage_to_feats(VkImageUsageFlags usage)
{
    uint64_t result;
    av_assert0(vive_vkc_flags(vkc_bits, sizeof(vkc_bits), usage, 1, &result)); return result;
}
AVVulkanDeviceQueueFamily *ff_vk_qf_find(FFVulkanContext *s, VkQueueFlagBits type,
                                         VkVideoCodecOperationFlagBitsKHR ops)
{
    uint64_t result;
    av_assert0(vive_vkc_queue(VKC_WORD(s), type, ops, &result)); return VKC_PTR(result);
}
int ff_vk_load_props(FFVulkanContext *s)
{
    uint64_t result;
    av_assert0(vive_vkc_properties(VKC_WORD(s), s->extensions, FF_VK_EXT_VIDEO_QUEUE,
                                   FF_VK_EXT_COOP_MATRIX, VK_MEMORY_PROPERTY_HOST_CACHED_BIT,
                                   AVERROR(ENOMEM), &result)); return (int)result;
}
void ff_vk_uninit(FFVulkanContext *s) { av_assert0(vive_vkc_release(VKC_WORD(s))); }
int ff_vk_init(FFVulkanContext *s, void *parent, AVBufferRef *device, AVBufferRef *frames)
{
    uint64_t result;
    av_assert0(vive_vkc_init(VKC_WORD(s), VKC_WORD(parent), VKC_WORD(device), VKC_WORD(frames),
                             FF_VK_EXT_VIDEO_QUEUE, FF_VK_EXT_COOP_MATRIX, VK_MEMORY_PROPERTY_HOST_CACHED_BIT,
                             AVERROR(ENOMEM), &result)); return (int)result;
}

bool ff_vkc_family_count(uint64_t ctx, uint64_t *n)
{
    *n = VKC_CTX(ctx)->hwctx->nb_qf;
    return true;
}
bool ff_vkc_family(uint64_t ctx, uint64_t i, uint64_t *ptr, uint64_t *id, uint64_t *flags, uint64_t *video)
{
    AVVulkanDeviceQueueFamily *q = &VKC_CTX(ctx)->hwctx->qf[i];
    *ptr = VKC_WORD(q); *id = q->idx; *flags = q->flags; *video = q->video_caps;
    return true;
}
bool ff_vkc_saved_id(uint64_t ctx, uint64_t i, uint64_t *id)
{
    *id = VKC_CTX(ctx)->qfs[i];
    return true;
}
bool ff_vkc_save_id(uint64_t ctx, uint64_t i, uint64_t id)
{
    VKC_CTX(ctx)->qfs[i] = id;
    return true;
}
bool ff_vkc_save_count(uint64_t ctx, uint64_t n)
{
    VKC_CTX(ctx)->nb_qfs = n;
    return true;
}
bool ff_vkc_chain_head(uint64_t ctx, uint64_t group, uint64_t *head, uint64_t *n)
{
    FFVulkanContext *s = VKC_CTX(ctx);
    if (!group) {
        s->props = (VkPhysicalDeviceProperties2){ .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2 };
        *head = VKC_WORD(&s->props); *n = VKC_COUNT(vkc_properties);
    } else {
        s->feats = (VkPhysicalDeviceFeatures2){ .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2 };
        *head = VKC_WORD(&s->feats); *n = VKC_COUNT(vkc_features);
    }
    return true;
}
bool ff_vkc_node_mask(uint64_t group, uint64_t i, uint64_t *mask)
{
    *mask = vkc_nodes(group)[i].extension;
    return true;
}
bool ff_vkc_append(uint64_t ctx, uint64_t group, uint64_t i, uint64_t tail, uint64_t *node)
{
    const VkCNode *field = &vkc_nodes(group)[i];
    VkBaseOutStructure *next = (void *)((uint8_t *)VKC_PTR(ctx) + field->offset);
    next->sType = field->tag;
    next->pNext = NULL;
    ((VkBaseOutStructure *)VKC_PTR(tail))->pNext = next;
    *node = VKC_WORD(next);
    return true;
}
bool ff_vkc_resize_layouts(uint64_t ctx, uint64_t n, uint64_t *ok)
{
    FFVulkanContext *s = VKC_CTX(ctx);
    VkImageLayout *p = av_realloc_array(s->host_image_copy_layouts, n, sizeof(*p));
    if (p) s->host_image_copy_layouts = p;
    *ok = p != NULL;
    return true;
}
bool ff_vkc_set_layouts(uint64_t ctx, uint64_t src, uint64_t dst, uint64_t active)
{
    FFVulkanContext *s = VKC_CTX(ctx);
    s->host_image_props.pCopySrcLayouts = active ? s->host_image_copy_layouts : NULL;
    s->host_image_props.pCopyDstLayouts = active ? s->host_image_copy_layouts + src : NULL;
    s->host_image_props.copySrcLayoutCount = src;
    s->host_image_props.copyDstLayoutCount = dst;
    return true;
}
bool ff_vkc_physical(uint64_t ctx)
{
    FFVulkanContext *s = VKC_CTX(ctx);
    s->vkfn.GetPhysicalDeviceProperties2(s->hwctx->phys_dev, &s->props);
    return true;
}
bool ff_vkc_layout_counts(uint64_t ctx, uint64_t *src, uint64_t *dst)
{
    FFVulkanContext *s = VKC_CTX(ctx);
    *src = s->host_image_props.copySrcLayoutCount;
    *dst = s->host_image_props.copyDstLayoutCount;
    return true;
}
bool ff_vkc_memory(uint64_t ctx, uint64_t *n)
{
    FFVulkanContext *s = VKC_CTX(ctx);
    s->vkfn.GetPhysicalDeviceMemoryProperties(s->hwctx->phys_dev, &s->mprops);
    *n = s->mprops.memoryTypeCount;
    return true;
}
bool ff_vkc_features(uint64_t ctx)
{
    FFVulkanContext *s = VKC_CTX(ctx);
    s->vkfn.GetPhysicalDeviceFeatures2(s->hwctx->phys_dev, &s->feats);
    return true;
}
bool ff_vkc_memory_flags(uint64_t ctx, uint64_t i, uint64_t *flags)
{
    *flags = VKC_CTX(ctx)->mprops.memoryTypes[i].propertyFlags;
    return true;
}
bool ff_vkc_cache_flags(uint64_t ctx, uint64_t flags)
{
    VKC_CTX(ctx)->host_cached_flag |= flags;
    return true;
}
bool ff_vkc_arrays_present(uint64_t ctx, uint64_t *yes)
{
    *yes = VKC_CTX(ctx)->qf_props != NULL;
    return true;
}
bool ff_vkc_query_families(uint64_t ctx, uint64_t fill, uint64_t *n)
{
    FFVulkanContext *s = VKC_CTX(ctx);
    uint32_t count = s->tot_nb_qfs;
    s->vkfn.GetPhysicalDeviceQueueFamilyProperties2(s->hwctx->phys_dev, &count, fill ? s->qf_props : NULL);
    *n = s->tot_nb_qfs = count;
    return true;
}
bool ff_vkc_create_array(uint64_t ctx, uint64_t group, uint64_t n, uint64_t *success)
{
    FFVulkanContext *s = VKC_CTX(ctx);
    switch (group) {
    case 0: *success = (s->qf_props = av_calloc(n, sizeof(*s->qf_props))) != NULL; break;
    case 1: *success = (s->query_props = av_calloc(n, sizeof(*s->query_props))) != NULL; break;
    case 2: *success = (s->video_props = av_calloc(n, sizeof(*s->video_props))) != NULL; break;
    default: *success = (s->coop_mat_props = av_malloc_array(n, sizeof(*s->coop_mat_props))) != NULL; break;
    }
    return true;
}
bool ff_vkc_free_array(uint64_t ctx, uint64_t group)
{
    FFVulkanContext *s = VKC_CTX(ctx);
    switch (group) {
    case 0: av_freep(&s->qf_props); break;
    case 1: av_freep(&s->query_props); break;
    case 2: av_freep(&s->video_props); break;
    case 3: av_freep(&s->coop_mat_props); break;
    default: av_freep(&s->host_image_copy_layouts); break;
    }
    return true;
}
bool ff_vkc_queue_header(uint64_t ctx, uint64_t i, uint64_t video)
{
    FFVulkanContext *s = VKC_CTX(ctx);
    s->qf_props[i] = (VkQueueFamilyProperties2){ .sType = VK_STRUCTURE_TYPE_QUEUE_FAMILY_PROPERTIES_2 };
    if (video) {
        s->qf_props[i].pNext = &s->query_props[i];
        s->query_props[i].sType = VK_STRUCTURE_TYPE_QUEUE_FAMILY_QUERY_RESULT_STATUS_PROPERTIES_KHR;
        s->query_props[i].pNext = &s->video_props[i];
        s->video_props[i].sType = VK_STRUCTURE_TYPE_QUEUE_FAMILY_VIDEO_PROPERTIES_KHR;
    }
    return true;
}
bool ff_vkc_matrix_query(uint64_t ctx, uint64_t fill, uint64_t *n)
{
    FFVulkanContext *s = VKC_CTX(ctx);
    s->vkfn.GetPhysicalDeviceCooperativeMatrixPropertiesKHR(s->hwctx->phys_dev, &s->coop_mat_props_nb,
                                                           fill ? s->coop_mat_props : NULL);
    *n = s->coop_mat_props_nb;
    return true;
}
bool ff_vkc_matrix_header(uint64_t ctx, uint64_t i)
{
    FFVulkanContext *s = VKC_CTX(ctx);
    s->coop_mat_props[i] = (VkCooperativeMatrixPropertiesKHR){
        .sType = VK_STRUCTURE_TYPE_COOPERATIVE_MATRIX_PROPERTIES_KHR };
    return true;
}
bool ff_vkc_unref(uint64_t ctx, uint64_t which)
{
    FFVulkanContext *s = VKC_CTX(ctx);
    av_buffer_unref(which ? &s->frames_ref : &s->device_ref);
    return true;
}
bool ff_vkc_reset(uint64_t ctx, uint64_t parent)
{
    FFVulkanContext *s = VKC_CTX(ctx);
    memset(s, 0, sizeof(*s));
    s->class = &vkc_class;
    s->log_parent = VKC_PTR(parent);
    return true;
}
bool ff_vkc_keep_frames(uint64_t ctx, uint64_t ref, uint64_t *device)
{
    FFVulkanContext *s = VKC_CTX(ctx);
    s->frames_ref = av_buffer_ref(VKC_PTR(ref));
    *device = 0;
    if (s->frames_ref) {
        s->frames = (AVHWFramesContext *)s->frames_ref->data;
        s->hwfc = s->frames->hwctx;
        *device = VKC_WORD(s->frames->device_ref);
    }
    return true;
}
bool ff_vkc_keep_device(uint64_t ctx, uint64_t ref, uint64_t *yes)
{
    FFVulkanContext *s = VKC_CTX(ctx);
    s->device_ref = av_buffer_ref(VKC_PTR(ref));
    *yes = s->device_ref != NULL;
    if (s->device_ref) {
        s->device = (AVHWDeviceContext *)s->device_ref->data;
        s->hwctx = s->device->hwctx;
    }
    return true;
}
bool ff_vkc_extension_mask(uint64_t ctx, uint64_t instance, uint64_t *flags)
{
    AVVulkanDeviceContext *hw = VKC_CTX(ctx)->hwctx;
    *flags = instance ? ff_vk_extensions_to_mask(hw->enabled_inst_extensions, hw->nb_enabled_inst_extensions)
                      : ff_vk_extensions_to_mask(hw->enabled_dev_extensions, hw->nb_enabled_dev_extensions);
    return true;
}
bool ff_vkc_load_functions(uint64_t ctx, uint64_t flags, uint64_t *status)
{
    FFVulkanContext *s = VKC_CTX(ctx);
    s->extensions = flags;
    *status = (int64_t)ff_vk_load_functions(s->device, &s->vkfn, s->extensions, 1, 1);
    return true;
}
