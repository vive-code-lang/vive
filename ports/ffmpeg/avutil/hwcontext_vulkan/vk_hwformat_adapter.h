/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vk_hwcontext_api.h>

#define VKHF_WORD(ptr) ((uint64_t)(uintptr_t)(ptr))
#define VKHF_PTR(type, word) ((type *)(uintptr_t)(word))

struct FFVkFormatEntry {
    VkFormat vkf;
    enum AVPixelFormat pixfmt;
    VkImageAspectFlags aspect;
    int vk_planes, nb_images, nb_images_fallback;
    VkFormat fallback[5];
};
#include <vk_hwformat_catalog.h>

typedef struct FFVKHWFOutput {
    VkFormat *formats;
    int *images;
    VkImageAspectFlags *aspect;
    VkImageUsageFlags *usage;
} FFVKHWFOutput;

static const struct FFVkFormatEntry *vk_find_format_entry(enum AVPixelFormat fmt)
{
    uint64_t pos;
    av_assert0(vive_vkhwf_lookup((unsigned)fmt, ff_vkhwf_index, sizeof(ff_vkhwf_index), &pos));
    return pos ? &vk_formats_list[pos - 1] : NULL;
}
const VkFormat *av_vkfmt_from_pixfmt(enum AVPixelFormat fmt)
{
    const struct FFVkFormatEntry *e = vk_find_format_entry(fmt);
    return e ? e->fallback : NULL;
}
bool ff_vkhwf_description(uint64_t entry, uint64_t *primary, uint64_t *planes,
                          uint64_t *images, uint64_t *count, uint64_t *aspect)
{
    const struct FFVkFormatEntry *e = VKHF_PTR(const struct FFVkFormatEntry, entry);
    *primary = e->vkf; *planes = e->vk_planes; *images = e->nb_images;
    *count = e->nb_images_fallback; *aspect = e->aspect;
    return true;
}
bool ff_vkhwf_separate(uint64_t entry, uint64_t i, uint64_t *format)
{
    *format = VKHF_PTR(const struct FFVkFormatEntry, entry)->fallback[i]; return true;
}
bool ff_vkhwf_features(uint64_t device, uint64_t format, uint64_t tiling, uint64_t *bits)
{
    VulkanDevicePriv *p = VKHF_PTR(AVHWDeviceContext, device)->hwctx;
    VkFormatProperties3 features = { .sType = VK_STRUCTURE_TYPE_FORMAT_PROPERTIES_3 };
    VkFormatProperties2 query = { .sType = VK_STRUCTURE_TYPE_FORMAT_PROPERTIES_2, .pNext = &features };
    p->vkctx.vkfn.GetPhysicalDeviceFormatProperties2(p->p.phys_dev, (VkFormat)format, &query);
    *bits = tiling == VK_IMAGE_TILING_LINEAR ? features.linearTilingFeatures : features.optimalTilingFeatures;
    return true;
}
bool ff_vkhwf_usage(uint64_t bits, uint64_t *usage)
{
    *usage = ff_vk_map_feats_to_usage(bits); return true;
}
bool ff_vkhwf_masks(uint64_t *basic, uint64_t *storage, uint64_t *usage_storage)
{
    *basic = VK_FORMAT_FEATURE_2_SAMPLED_IMAGE_BIT | VK_FORMAT_FEATURE_2_TRANSFER_SRC_BIT |
             VK_FORMAT_FEATURE_2_TRANSFER_DST_BIT;
    *storage = VK_FORMAT_FEATURE_2_STORAGE_IMAGE_BIT; *usage_storage = VK_IMAGE_USAGE_STORAGE_BIT;
    return true;
}
bool ff_vkhwf_put_format(uint64_t output, uint64_t i, uint64_t fmt)
{
    FFVKHWFOutput *o = VKHF_PTR(FFVKHWFOutput, output);
    if (o->formats) o->formats[i] = (VkFormat)fmt;
    return true;
}
bool ff_vkhwf_put_properties(uint64_t output, uint64_t count, uint64_t aspect, uint64_t usage)
{
    FFVKHWFOutput *o = VKHF_PTR(FFVKHWFOutput, output);
    if (o->images) *o->images = (int)count;
    if (o->aspect) *o->aspect = (VkImageAspectFlags)aspect;
    if (o->usage) *o->usage = (VkImageUsageFlags)usage;
    return true;
}
static int vkfmt_from_pixfmt2(AVHWDeviceContext *dev, enum AVPixelFormat fmt, VkImageTiling tiling,
                              VkFormat fmts[AV_NUM_DATA_POINTERS], int *images, VkImageAspectFlags *aspect,
                              VkImageUsageFlags *usage, int disable_multiplane, int need_storage)
{
    const struct FFVkFormatEntry *entry = vk_find_format_entry(fmt);
    FFVKHWFOutput result = { fmts, images, aspect, usage };
    uint64_t status;
    av_assert0(vive_vkhwf_choose(VKHF_WORD(dev), VKHF_WORD(entry), tiling, (unsigned)disable_multiplane,
                                (unsigned)need_storage, VKHF_WORD(&result), AVERROR(EINVAL), AVERROR(ENOTSUP), &status));
    return (int)status;
}
bool ff_vkhwf_device_policy(uint64_t dev, uint64_t *tiling, uint64_t *disable, uint64_t *max)
{
    const VulkanDevicePriv *p = VKHF_PTR(AVHWDeviceContext, dev)->hwctx;
    *tiling = p->use_linear_images ? VK_IMAGE_TILING_LINEAR : VK_IMAGE_TILING_OPTIMAL;
    *disable = (unsigned)p->disable_multiplane; *max = p->props.properties.limits.maxImageDimension2D;
    return true;
}
bool ff_vkhwf_catalog_at(uint64_t i, uint64_t *entry, uint64_t *fmt)
{
    *entry = VKHF_WORD(&vk_formats_list[i]); *fmt = vk_formats_list[i].pixfmt; return true;
}
bool ff_vkhwf_allocate_list(uint64_t n, uint64_t *list)
{
    *list = VKHF_WORD(av_malloc_array(n, sizeof(enum AVPixelFormat))); return true;
}
bool ff_vkhwf_list_write(uint64_t list, uint64_t i, uint64_t fmt)
{
    VKHF_PTR(enum AVPixelFormat, list)[i] = (enum AVPixelFormat)fmt; return true;
}
bool ff_vkhwf_constraints_list(uint64_t value, uint64_t hw, uint64_t list)
{
    AVHWFramesConstraints *c = VKHF_PTR(AVHWFramesConstraints, value);
    if (hw) c->valid_hw_formats = VKHF_PTR(enum AVPixelFormat, list);
    else c->valid_sw_formats = VKHF_PTR(enum AVPixelFormat, list);
    return true;
}
bool ff_vkhwf_set_limits(uint64_t value, uint64_t min, uint64_t max)
{
    AVHWFramesConstraints *c = VKHF_PTR(AVHWFramesConstraints, value);
    c->min_width = c->min_height = (int)min; c->max_width = c->max_height = (int)max; return true;
}
static int vulkan_frames_get_constraints(AVHWDeviceContext *ctx, const void *config, AVHWFramesConstraints *c)
{
    uint64_t status;
    av_assert0(vive_vkhwf_constraints(VKHF_WORD(ctx), VKHF_WORD(c), FF_ARRAY_ELEMS(vk_formats_list),
                                      AV_PIX_FMT_VULKAN, AV_PIX_FMT_NONE, AVERROR(ENOMEM), &status));
    return (int)status;
}
bool ff_vkhwf_publish(uint64_t slot, uint64_t list)
{
    *VKHF_PTR(enum AVPixelFormat *, slot) = VKHF_PTR(enum AVPixelFormat, list); return true;
}
static int vulkan_transfer_get_formats(AVHWFramesContext *frames, enum AVHWFrameTransferDirection dir,
                                       enum AVPixelFormat **formats)
{
    uint64_t status;
    av_assert0(vive_vkhwf_transfer_formats(VKHF_WORD(formats), frames->sw_format, AV_PIX_FMT_CUDA,
                                           CONFIG_CUDA, AV_PIX_FMT_NONE, AVERROR(ENOMEM), &status));
    return (int)status;
}
bool ff_vkhwf_frame_new(uint64_t *frame) { *frame = VKHF_WORD(av_mallocz(sizeof(AVVkFrame))); return true; }
bool ff_vkhwf_private_new(uint64_t frame, uint64_t *ptr)
{
    AVVkFrame *f = VKHF_PTR(AVVkFrame, frame);
    f->internal = av_mallocz(sizeof(*f->internal)); *ptr = VKHF_WORD(f->internal); return true;
}
bool ff_vkhwf_mutex_init(uint64_t ptr, uint64_t *error)
{
    *error = (int64_t)pthread_mutex_init(&VKHF_PTR(AVVkFrameInternal, ptr)->update_mutex, NULL);
    return true;
}
bool ff_vkhwf_free(uint64_t ptr) { av_free(VKHF_PTR(void, ptr)); return true; }
AVVkFrame *av_vk_frame_alloc(void)
{
    uint64_t result;
    av_assert0(vive_vkhwf_allocate_frame(&result)); return VKHF_PTR(AVVkFrame, result);
}

#undef VKHF_WORD
#undef VKHF_PTR
