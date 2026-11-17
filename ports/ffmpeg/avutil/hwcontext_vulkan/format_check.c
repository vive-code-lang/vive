/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Include the configured backend so its private negotiation routine can use a
 * controlled VkPhysicalDevice. Output records contain values, never addresses. */
#include <stdlib.h>
#include <stdio.h>
#ifndef VIVE_VK_BACKEND_SOURCE
#define VIVE_VK_BACKEND_SOURCE "libavutil/hwcontext_vulkan.c"
#endif
#include VIVE_VK_BACKEND_SOURCE

#define REQUIRE(expr) do { if (!(expr)) { fprintf(stderr, "line %d: %s\n", __LINE__, #expr); abort(); } } while (0)

static const VkFormatFeatureFlags2 basic = VK_FORMAT_FEATURE_2_SAMPLED_IMAGE_BIT |
                                          VK_FORMAT_FEATURE_2_TRANSFER_SRC_BIT |
                                          VK_FORMAT_FEATURE_2_TRANSFER_DST_BIT;
static VkFormatFeatureFlags2 modes[5];
static int primary, secondary, queries;
static VkFormat queried[2];

static VKAPI_ATTR void VKAPI_CALL properties(VkPhysicalDevice device, VkFormat format, VkFormatProperties2 *p)
{
    VkFormatProperties3 *f = p->pNext;
    REQUIRE(p->sType == VK_STRUCTURE_TYPE_FORMAT_PROPERTIES_2 && f->sType == VK_STRUCTURE_TYPE_FORMAT_PROPERTIES_3);
    int mode = queries ? secondary : primary;
    queried[queries++ & 1] = format;
    f->optimalTilingFeatures = modes[mode];
    f->linearTilingFeatures = modes[(mode + 2) % FF_ARRAY_ELEMS(modes)];
}
static void number(uint32_t n) { REQUIRE(fwrite(&n,sizeof(n),1,stdout) == 1); }

int main(void)
{
    VulkanDevicePriv priv = { 0 };
    AVHWDeviceContext dev = { .hwctx = &priv };
    AVHWFramesContext frame = { .sw_format = AV_PIX_FMT_NV12 };
    unsigned decisions = 0, same_format_storage = 0;
    modes[0] = 0; modes[1] = VK_FORMAT_FEATURE_2_SAMPLED_IMAGE_BIT;
    modes[2] = basic; modes[3] = basic | VK_FORMAT_FEATURE_2_STORAGE_IMAGE_BIT;
    modes[4] = modes[3] | VK_FORMAT_FEATURE_2_COLOR_ATTACHMENT_BIT;
    priv.vkctx.vkfn.GetPhysicalDeviceFormatProperties2 = properties;
    priv.props.properties.limits.maxImageDimension2D = 8192;
    for (int p = -2; p < AV_PIX_FMT_NB + 3; p++) {
        const VkFormat *fallback = av_vkfmt_from_pixfmt(p);
        const struct FFVkFormatEntry *entry = vk_find_format_entry(p);
        REQUIRE((entry ? entry->fallback : NULL) == fallback);
        number(p); number(!!fallback);
        if (fallback) for (int i = 0; i < 5; i++) number(fallback[i]);
        for (primary = 0; primary < 5; primary++) for (secondary = 0; secondary < 5; secondary++)
            for (int tiling = 0; tiling <= 1; tiling++) for (int flags = 0; flags < 4; flags++) {
                VkFormat formats[AV_NUM_DATA_POINTERS] = { VK_FORMAT_UNDEFINED };
                VkImageAspectFlags aspect = UINT32_MAX;
                VkImageUsageFlags usage = UINT32_MAX;
                int n = -1, disable = flags & 1, storage = flags & 2;
                /* In 8.1.1 this one branch consults an uninitialized features
                 * word when reporting usage. All other outputs have an oracle. */
                int undefined_usage = entry && disable && entry->vk_planes > 1 && entry->vkf == fallback[0];
                queries = 0; queried[0] = queried[1] = 0;
                int ret = vkfmt_from_pixfmt2(&dev, p, tiling, formats, &n, &aspect,
                                            undefined_usage ? NULL : &usage, disable, storage);
                number(ret); number(queries); number(queried[0]); number(queried[1]);
                number(n); number(aspect); number(usage);
                for (int i = 0; i < AV_NUM_DATA_POINTERS; i++) number(formats[i]);
#ifdef VIVE_VK_CHECKED
                if (undefined_usage && ret == 0) {
                    queries = 0;
                    REQUIRE(!vkfmt_from_pixfmt2(&dev, p, tiling, NULL, NULL, NULL, &usage, disable, storage));
                    VkFormatFeatureFlags2 supported = modes[(primary + (tiling == VK_IMAGE_TILING_LINEAR ? 2 : 0)) % 5];
                    REQUIRE(usage == ff_vk_map_feats_to_usage(supported));
                }
#endif
                same_format_storage += undefined_usage && ret == 0;
                decisions++;
            }
    }
    primary = secondary = 3;
    for (int opts = 0; opts < 4; opts++) {
        AVHWFramesConstraints c = { 0 };
        priv.disable_multiplane = opts & 1; priv.use_linear_images = opts & 2;
        queries = 0;
        int ret = vulkan_frames_get_constraints(&dev, NULL, &c);
        number(ret); number(queries); number(c.min_width); number(c.min_height); number(c.max_width); number(c.max_height);
        REQUIRE(ret == 0);
        for (int i = 0;; i++) {
            number(c.valid_sw_formats[i]);
            if (c.valid_sw_formats[i] == AV_PIX_FMT_NONE) break;
        }
        number(c.valid_hw_formats[0]); number(c.valid_hw_formats[1]);
        av_freep(&c.valid_sw_formats); av_freep(&c.valid_hw_formats);
    }
    for (int dir = 0; dir < 2; dir++) for (int refuse = 0; refuse < 2; refuse++) {
        enum AVPixelFormat *list = NULL;
        if (refuse) av_max_alloc(1);
        int ret = vulkan_transfer_get_formats(&frame, dir, &list);
        if (refuse) av_max_alloc(SIZE_MAX);
        number(ret); number(!!list);
        if (list) for (int i = 0;; i++) {
            number(list[i]);
            if (list[i] == AV_PIX_FMT_NONE) break;
        }
        av_freep(&list);
    }
    av_max_alloc(1);
    AVVkFrame *vf = av_vk_frame_alloc();
    av_max_alloc(SIZE_MAX);
    REQUIRE(!vf);
    vf = av_vk_frame_alloc(); REQUIRE(vf && vf->internal);
    REQUIRE(!pthread_mutex_trylock(&vf->internal->update_mutex));
    REQUIRE(!pthread_mutex_unlock(&vf->internal->update_mutex));
    REQUIRE(!pthread_mutex_destroy(&vf->internal->update_mutex));
    av_free(vf->internal); av_free(vf);
    fprintf(stderr, "%u device format decisions; %u equal-format usage cases\n", decisions, same_format_storage);
    return 0;
}
