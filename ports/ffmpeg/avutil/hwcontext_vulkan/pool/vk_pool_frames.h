/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vk_pool_api.h>

typedef struct FFVkPoolFrames {
    AVHWFramesContext *hwfc;
    const struct FFVkFormatEntry *format;
    const VkVideoProfileListInfoKHR *profiles;
    AVVkFrame *test;
    uint64_t modifier;
} FFVkPoolFrames;
#define VKPF ((FFVkPoolFrames *)(uintptr_t)s)
#define VKPF_FR ((VulkanFramesPriv *)VKPF->hwfc->hwctx)
#define VKPF_FC (&VKPF_FR->p)
#define VKPF_DEV ((VulkanDevicePriv *)VKPF->hwfc->device_ctx->hwctx)
#define VKPF_FN (&VKPF_DEV->vkctx.vkfn)

bool ff_vkhwp_defaults(uint64_t s, uint64_t *layers, uint64_t *linear, uint64_t *drm, uint64_t *disable, uint64_t *flag_disable)
{
    *layers = VKPF_FC->nb_layers;
    *linear = !!VKPF_DEV->use_linear_images;
    *drm = VKPF_FC->tiling == VK_IMAGE_TILING_DRM_FORMAT_MODIFIER_EXT;
    *disable = !!VKPF_DEV->disable_multiplane;
    *flag_disable = !!(VKPF_FC->flags & AV_VK_FRAME_FLAG_DISABLE_MULTIPLANE);
    return true;
}
bool ff_vkhwp_one_layer(uint64_t s)
{
    VKPF_FC->nb_layers = 1;
    return true;
}
bool ff_vkhwp_linear_tiling(uint64_t s)
{
    VKPF_FC->tiling = VK_IMAGE_TILING_LINEAR;
    return true;
}
bool ff_vkhwp_find_format(uint64_t s, uint64_t *found)
{
    VKPF->format = vk_find_format_entry(VKPF->hwfc->sw_format);
    *found = !!VKPF->format;
    return true;
}
bool ff_vkhwp_format_info(uint64_t s, uint64_t *first, uint64_t *primary, uint64_t *fallbacks, uint64_t *vkplanes)
{
    *first = VKPF_FC->format[0];
    *primary = VKPF->format->vkf;
    *fallbacks = VKPF->format->nb_images_fallback;
    *vkplanes = VKPF->format->vk_planes;
    return true;
}
bool ff_vkhwp_fallback_row(uint64_t s, uint64_t i, uint64_t *actual, uint64_t *expected)
{
    *actual = VKPF_FC->format[i];
    *expected = VKPF->format->fallback[i];
    return true;
}
bool ff_vkhwp_format_support(uint64_t s, uint64_t select, uint64_t disable, uint64_t storage, uint64_t *status, uint64_t *flags)
{
    VkImageUsageFlags supported = 0;
    *status = vkfmt_from_pixfmt2(VKPF->hwfc->device_ctx, VKPF->hwfc->sw_format, VKPF_FC->tiling,
                                 select ? VKPF_FC->format : NULL, NULL, NULL, &supported, disable, storage);
    *flags = supported;
    return true;
}
bool ff_vkhwp_flags(uint64_t s, uint64_t *usage, uint64_t *flags)
{
    *usage = VKPF_FC->usage;
    *flags = VKPF_FC->img_flags;
    return true;
}
bool ff_vkhwp_usage_masks(uint64_t *basic, uint64_t *host, uint64_t *encode, uint64_t *decode_dpb,
                          uint64_t *decode_dst, uint64_t *encode_dpb, uint64_t *storage, uint64_t *sampled)
{
    *basic = VK_IMAGE_USAGE_TRANSFER_DST_BIT | VK_IMAGE_USAGE_TRANSFER_SRC_BIT | VK_IMAGE_USAGE_STORAGE_BIT | VK_IMAGE_USAGE_SAMPLED_BIT;
    *host = VK_IMAGE_USAGE_HOST_TRANSFER_BIT_EXT;
    *encode = VK_IMAGE_USAGE_VIDEO_ENCODE_SRC_BIT_KHR;
    *decode_dpb = VK_IMAGE_USAGE_VIDEO_DECODE_DPB_BIT_KHR;
    *decode_dst = VK_IMAGE_USAGE_VIDEO_DECODE_DST_BIT_KHR;
    *encode_dpb = VK_IMAGE_USAGE_VIDEO_ENCODE_DPB_BIT_KHR;
    *storage = VK_IMAGE_USAGE_STORAGE_BIT;
    *sampled = VK_IMAGE_USAGE_SAMPLED_BIT;
    return true;
}
bool ff_vkhwp_image_masks(uint64_t *mutable, uint64_t *alias, uint64_t *extended, uint64_t *independent)
{
    *mutable = VK_IMAGE_CREATE_MUTABLE_FORMAT_BIT;
    *alias = VK_IMAGE_CREATE_ALIAS_BIT;
    *extended = VK_IMAGE_CREATE_EXTENDED_USAGE_BIT;
    *independent = VK_IMAGE_CREATE_VIDEO_PROFILE_INDEPENDENT_BIT_KHR;
    return true;
}
bool ff_vkhwp_features(uint64_t s, uint64_t *host, uint64_t *nvidia, uint64_t *molten, uint64_t *encode,
                       uint64_t *maintenance, uint64_t *drm)
{
    *host = !!(VKPF_DEV->vkctx.extensions & FF_VK_EXT_HOST_IMAGE_COPY);
    *nvidia = VKPF_DEV->dprops.driverID == VK_DRIVER_ID_NVIDIA_PROPRIETARY;
    *molten = VKPF_DEV->dprops.driverID == VK_DRIVER_ID_MOLTENVK;
    *encode = !!(VKPF_DEV->vkctx.extensions & FF_VK_EXT_VIDEO_ENCODE_QUEUE);
    *maintenance = !!(VKPF_DEV->vkctx.extensions & FF_VK_EXT_VIDEO_MAINTENANCE_1);
    *drm = !!(VKPF_DEV->vkctx.extensions & FF_VK_EXT_DRM_MODIFIER_FLAGS);
    return true;
}
bool ff_vkhwp_store_flags(uint64_t s, uint64_t usage, uint64_t flags)
{
    VKPF_FC->usage = usage;
    VKPF_FC->img_flags = flags;
    return true;
}
bool ff_vkhwp_profile_count(uint64_t s, uint64_t *count)
{
    VKPF->profiles = ff_vk_find_struct(VKPF_FC->create_pnext, VK_STRUCTURE_TYPE_VIDEO_PROFILE_LIST_INFO_KHR);
    *count = VKPF->profiles ? VKPF->profiles->profileCount : 0;
    return true;
}
bool ff_vkhwp_profile(uint64_t s, uint64_t i, uint64_t *op)
{
    *op = VKPF->profiles->pProfiles[i].videoCodecOperation;
    return true;
}
bool ff_vkhwp_failure(uint64_t s, uint64_t reason, uint64_t *status)
{
    *status = AVERROR(EINVAL);
    switch (reason) {
    case 0: av_log(VKPF->hwfc, AV_LOG_ERROR, "Unsupported pixel format: %s!\n", av_get_pix_fmt_name(VKPF->hwfc->sw_format)); break;
    case 1: av_log(VKPF->hwfc, AV_LOG_ERROR, "Incompatible Vulkan format given for the current sw_format %s!\n", av_get_pix_fmt_name(VKPF->hwfc->sw_format)); break;
    case 2: av_log(VKPF->hwfc, AV_LOG_ERROR, "Unsupported sw format: %s!\n", av_get_pix_fmt_name(VKPF->hwfc->sw_format)); break;
    case 3:
        av_log(VKPF->hwfc, AV_LOG_ERROR, "No DRM format modifier properties found for modifier 0x%016"PRIx64"\n", VKPF->modifier);
        *status = AVERROR_EXTERNAL;
        break;
    case 4: *status = AVERROR(ENOMEM); break;
    }
    return true;
}
bool ff_vkhwp_lock_callbacks(uint64_t s, uint64_t *locked, uint64_t *unlocked)
{
    *locked = !!VKPF_FC->lock_frame;
    *unlocked = !!VKPF_FC->unlock_frame;
    return true;
}
bool ff_vkhwp_set_lock(uint64_t s, uint64_t kind)
{
    if (kind == 0) VKPF_FC->lock_frame = lock_frame;
    else VKPF_FC->unlock_frame = unlock_frame;
    return true;
}
bool ff_vkhwp_queues(uint64_t s, uint64_t *compute, uint64_t *transfer)
{
    *compute = VKPF_DEV->compute_qf->num;
    *transfer = VKPF_DEV->transfer_qf->num;
    return true;
}
static FFVkExecPool *ff_vkhwp_exec_pool(VulkanFramesPriv *fp, uint64_t kind)
{
    FFVkExecPool *pools[] = { &fp->compute_exec, &fp->upload_exec, &fp->download_exec };
    return pools[kind];
}
bool ff_vkhwp_pool_init(uint64_t s, uint64_t kind, uint64_t count, uint64_t *status)
{
    *status = ff_vk_exec_pool_init(&VKPF_DEV->vkctx, kind ? VKPF_DEV->transfer_qf : VKPF_DEV->compute_qf,
                                   ff_vkhwp_exec_pool(VKPF_FR, kind), count, 0, 0, 0, NULL);
    return true;
}
bool ff_vkhwp_test_image(uint64_t s, uint64_t *status)
{
    *status = create_frame(VKPF->hwfc, &VKPF->test, VKPF_FC->tiling, VKPF_FC->usage, VKPF_FC->img_flags,
                           VKPF_FC->nb_layers, VKPF_FC->create_pnext);
    return true;
}
bool ff_vkhwp_image_mod(uint64_t s, uint64_t *status, uint64_t *mod)
{
    VkImageDrmFormatModifierPropertiesEXT props = { .sType = VK_STRUCTURE_TYPE_IMAGE_DRM_FORMAT_MODIFIER_PROPERTIES_EXT };
    VkResult ret = VKPF_FN->GetImageDrmFormatModifierPropertiesEXT(VKPF_DEV->p.act_dev, VKPF->test->img[0], &props);
    if (ret != VK_SUCCESS)
        av_log(VKPF->hwfc, AV_LOG_ERROR, "Failed to get image DRM format modifier properties");
    *status = ret == VK_SUCCESS ? 0 : AVERROR_EXTERNAL;
    VKPF->modifier = *mod = props.drmFormatModifier;
    return true;
}
static uint32_t ff_vkhwp_mod_query(FFVkPoolFrames *call, uint64_t plane, VkDrmFormatModifierPropertiesEXT *items, uint32_t count)
{
    VulkanDevicePriv *dev = call->hwfc->device_ctx->hwctx;
    VkDrmFormatModifierPropertiesListEXT mods = {
        .sType = VK_STRUCTURE_TYPE_DRM_FORMAT_MODIFIER_PROPERTIES_LIST_EXT,
        .drmFormatModifierCount = count, .pDrmFormatModifierProperties = items,
    };
    VkFormatProperties2 props = { .sType = VK_STRUCTURE_TYPE_FORMAT_PROPERTIES_2, .pNext = &mods };
    dev->vkctx.vkfn.GetPhysicalDeviceFormatProperties2(dev->p.phys_dev, call->format->fallback[plane], &props);
    return mods.drmFormatModifierCount;
}
bool ff_vkhwp_mod_count(uint64_t s, uint64_t plane, uint64_t *count)
{
    *count = ff_vkhwp_mod_query(VKPF, plane, NULL, 0);
    return true;
}
bool ff_vkhwp_mod_alloc(uint64_t count, uint64_t *ptr)
{
    *ptr = (uintptr_t)av_calloc(count, sizeof(VkDrmFormatModifierPropertiesEXT));
    return true;
}
bool ff_vkhwp_mod_read(uint64_t s, uint64_t plane, uint64_t ptr, uint64_t count, uint64_t *actual)
{
    *actual = ff_vkhwp_mod_query(VKPF, plane, (void *)(uintptr_t)ptr, count);
    return true;
}
bool ff_vkhwp_mod_key(uint64_t ptr, uint64_t i, uint64_t *key)
{
    *key = ((VkDrmFormatModifierPropertiesEXT *)(uintptr_t)ptr)[i].drmFormatModifier;
    return true;
}
bool ff_vkhwp_mod_store(uint64_t s, uint64_t plane, uint64_t ptr, uint64_t i)
{
    VKPF_FR->drm_format_modifier_properties[plane] = ((VkDrmFormatModifierPropertiesEXT *)(uintptr_t)ptr)[i];
    return true;
}
bool ff_vkhwp_free_ptr(uint64_t ptr)
{
    av_free((void *)(uintptr_t)ptr);
    return true;
}
bool ff_vkhwp_test_free(uint64_t s)
{
    vulkan_frame_free(VKPF->hwfc, VKPF->test);
    return true;
}
bool ff_vkhwp_has_pool(uint64_t s, uint64_t *present)
{
    *present = !!VKPF->hwfc->pool;
    return true;
}
bool ff_vkhwp_install_pool(uint64_t s, uint64_t *status)
{
    ffhwframesctx(VKPF->hwfc)->pool_internal = av_buffer_pool_init2(sizeof(AVVkFrame), VKPF->hwfc, vulkan_pool_alloc, NULL);
    *status = ffhwframesctx(VKPF->hwfc)->pool_internal ? 0 : AVERROR(ENOMEM);
    return true;
}
bool ff_vkhwp_owned_modifiers(uint64_t s, uint64_t *list, uint64_t *attrs)
{
    *list = !!VKPF_FR->modifier_info;
    *attrs = *list && VKPF_FR->modifier_info->pDrmFormatModifiers;
    return true;
}
bool ff_vkhwp_drop_mod(uint64_t s, uint64_t kind)
{
    if (kind) av_freep(&VKPF_FR->modifier_info);
    else av_freep(&VKPF_FR->modifier_info->pDrmFormatModifiers);
    return true;
}
bool ff_vkhwp_pool_free(uint64_t s, uint64_t kind)
{
    ff_vk_exec_pool_free(&VKPF_DEV->vkctx, ff_vkhwp_exec_pool(VKPF_FR, kind));
    return true;
}
bool ff_vkhwp_tmp_free(uint64_t s)
{
    av_buffer_pool_uninit(&VKPF_FR->tmp);
    return true;
}
static void vulkan_frames_uninit(AVHWFramesContext *hwfc)
{
    FFVkPoolFrames call = { .hwfc = hwfc };
    av_assert0(vive_vkhwp_frames_uninit((uintptr_t)&call));
}
static int vulkan_frames_init(AVHWFramesContext *hwfc)
{
    FFVkPoolFrames call = { .hwfc = hwfc };
    uint64_t status;
    av_assert0(vive_vkhwp_frames_init((uintptr_t)&call, &status));
    return (int)status;
}

bool ff_vkhwp_fetch_buffer(uint64_t s, uint64_t frame, uint64_t *present)
{
    AVFrame *f = (void *)(uintptr_t)frame;
    AVHWFramesContext *fc = (void *)(uintptr_t)s;
    f->buf[0] = av_buffer_pool_get(fc->pool);
    *present = !!f->buf[0];
    return true;
}
bool ff_vkhwp_assign_buffer(uint64_t s, uint64_t frame)
{
    AVFrame *f = (void *)(uintptr_t)frame;
    AVHWFramesContext *fc = (void *)(uintptr_t)s;
    f->data[0] = f->buf[0]->data;
    f->format = AV_PIX_FMT_VULKAN;
    f->width = fc->width;
    f->height = fc->height;
    return true;
}
static int vulkan_get_buffer(AVHWFramesContext *hwfc, AVFrame *frame)
{
    uint64_t status;
    av_assert0(vive_vkhwp_get_buffer((uintptr_t)hwfc, (uintptr_t)frame, AVERROR(ENOMEM), &status));
    return (int)status;
}
#undef VKPF_FN
#undef VKPF_DEV
#undef VKPF_FC
#undef VKPF_FR
#undef VKPF
