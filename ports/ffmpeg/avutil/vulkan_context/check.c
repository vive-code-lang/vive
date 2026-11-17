/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/vulkan.h"
#include "libavutil/mem.h"

#ifdef VKC_TEST_ALLOC
static int fail_query, fail_matrix, ncalls;
void *vkc_test_calloc(size_t n, size_t size);
void *vkc_test_array(size_t n, size_t size);
void *vkc_test_calloc(size_t n, size_t size)
{
    if (fail_query && ++ncalls == 2) return NULL;
    return av_calloc(n, size);
}
void *vkc_test_array(size_t n, size_t size)
{
    if (fail_matrix && size == sizeof(VkCooperativeMatrixPropertiesKHR)) return NULL;
    return av_malloc_array(n, size);
}
#endif

static unsigned layouts, queue_count, matrices;
static void num(uint64_t n) { fwrite(&n, sizeof(n), 1, stdout); }
static void require(int b) { if (!b) abort(); }
static void VKAPI_CALL props(VkPhysicalDevice dev, VkPhysicalDeviceProperties2 *out)
{
    (void)dev;
    for (VkBaseOutStructure *p = (void *)out; p; p = p->pNext) {
        num(p->sType);
        if (p->sType == VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_HOST_IMAGE_COPY_PROPERTIES_EXT) {
            VkPhysicalDeviceHostImageCopyPropertiesEXT *h = (void *)p;
            num(h->pCopySrcLayouts != NULL); num(h->pCopyDstLayouts != NULL);
            unsigned src = layouts, dst = layouts ? layouts + 3 : 0;
            if (h->pCopySrcLayouts) {
                if (src > h->copySrcLayoutCount) src = h->copySrcLayoutCount;
                for (unsigned i = 0; i < src; i++) h->pCopySrcLayouts[i] = i % 5;
            }
            if (h->pCopyDstLayouts) {
                if (dst > h->copyDstLayoutCount) dst = h->copyDstLayoutCount;
                for (unsigned i = 0; i < dst; i++) h->pCopyDstLayouts[i] = i % 11;
            }
            h->copySrcLayoutCount = src; h->copyDstLayoutCount = dst;
        }
    }
    num(0);
}
static void VKAPI_CALL feats(VkPhysicalDevice dev, VkPhysicalDeviceFeatures2 *out)
{
    (void)dev;
    for (VkBaseOutStructure *p = (void *)out; p; p = p->pNext) num(p->sType);
    num(0); out->features.robustBufferAccess = 1;
}
static void VKAPI_CALL memory(VkPhysicalDevice dev, VkPhysicalDeviceMemoryProperties *out)
{
    (void)dev; out->memoryTypeCount = 3;
    out->memoryTypes[1].propertyFlags = VK_MEMORY_PROPERTY_HOST_CACHED_BIT | VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT;
}
static void VKAPI_CALL queues(VkPhysicalDevice dev, uint32_t *n, VkQueueFamilyProperties2 *out)
{
    (void)dev;
    if (out) {
        require(*n == queue_count);
        for (unsigned i = 0; i < *n; i++) {
            for (VkBaseOutStructure *p = (void *)&out[i]; p; p = p->pNext) num(p->sType);
            num(0); out[i].queueFamilyProperties.timestampValidBits = i + 9;
        }
    } else *n = queue_count;
}
static VkResult VKAPI_CALL matrix(VkPhysicalDevice dev, uint32_t *n, VkCooperativeMatrixPropertiesKHR *out)
{
    (void)dev;
    if (out) {
        require(*n == matrices);
        for (unsigned i = 0; i < *n; i++) { num(out[i].sType); require(!out[i].pNext); out[i].MSize = 23 + i; }
    } else *n = matrices;
    return VK_SUCCESS;
}
static int probe(FFVulkanExtensions ext, unsigned round, int twice)
{
    FFVulkanContext s = {0}; AVVulkanDeviceContext hw = {0};
    s.hwctx = &hw; s.extensions = ext;
    s.vkfn.GetPhysicalDeviceProperties2 = props; s.vkfn.GetPhysicalDeviceFeatures2 = feats;
    s.vkfn.GetPhysicalDeviceMemoryProperties = memory; s.vkfn.GetPhysicalDeviceQueueFamilyProperties2 = queues;
    s.vkfn.GetPhysicalDeviceCooperativeMatrixPropertiesKHR = matrix;
    const int ids[] = {47, 2, 47, 830, 2, 12, 5};
    hw.nb_qf = 7;
    for (int i = 0; i < hw.nb_qf; i++) {
        hw.qf[i].idx = ids[i]; hw.qf[i].flags = 1U << (i % 3); hw.qf[i].video_caps = (2 * i + 1) & 7;
    }
    const unsigned lens[] = {0, 5, 509, 512, 713};
    layouts = lens[round % 5]; queue_count = round % 4; matrices = 1 + round % 5;
    for (int pass = 0; pass <= twice; pass++) {
        int status = ff_vk_load_props(&s);
        num(status);
        if (status < 0) { ff_vk_uninit(&s); return status; }
        num(s.nb_qfs); num(s.host_cached_flag); num(s.feats.features.robustBufferAccess);
        for (int j = 0; j < s.nb_qfs; j++) num(s.qfs[j]);
        for (int j = 0; j < s.tot_nb_qfs; j++) num(s.qf_props[j].queueFamilyProperties.timestampValidBits);
        for (unsigned j = 0; j < s.coop_mat_props_nb; j++) num(s.coop_mat_props[j].MSize);
        VkPhysicalDeviceHostImageCopyPropertiesEXT *h = &s.host_image_props;
        num(h->copySrcLayoutCount); num(h->copyDstLayoutCount);
        for (unsigned j = 0; j < h->copySrcLayoutCount; j++) num(h->pCopySrcLayouts[j]);
        for (unsigned j = 0; j < h->copyDstLayoutCount; j++) num(h->pCopyDstLayouts[j]);
        for (unsigned flags = 0; flags < 9; flags++)
            for (unsigned ops = 0; ops < 9; ops++) {
                AVVulkanDeviceQueueFamily *q = ff_vk_qf_find(&s, flags, ops);
                num(q ? (uint64_t)(q - hw.qf) : UINT64_MAX);
            }
    }
    ff_vk_uninit(&s);
    require(!s.qf_props && !s.query_props && !s.video_props && !s.host_image_copy_layouts && !s.coop_mat_props);
    return 0;
}
int main(int argc, char **argv)
{
    const FFVulkanExtensions all = FF_VK_EXT_HOST_IMAGE_COPY | FF_VK_EXT_PUSH_DESCRIPTOR |
        FF_VK_EXT_EXTERNAL_HOST_MEMORY | FF_VK_EXT_ATOMIC_FLOAT | FF_VK_EXT_VIDEO_QUEUE | FF_VK_EXT_COOP_MATRIX;
#ifdef VKC_TEST_ALLOC
    if (argc == 2 && (!strcmp(argv[1], "--fail-query") || !strcmp(argv[1], "--fail-matrix"))) {
        fail_query = !strcmp(argv[1], "--fail-query");
        fail_matrix = !fail_query;
        return probe(all, 1, 0) != AVERROR(ENOMEM);
    }
#endif
    if (argc == 2 && !strcmp(argv[1], "--twice")) return !!probe(all, 2, 1);
    if (argc == 2 && !strcmp(argv[1], "--refuse")) {
        av_max_alloc(1);
        int rc = probe(all, 1, 0);
        av_max_alloc(SIZE_MAX);
        return rc != AVERROR(ENOMEM);
    }
    for (int i = -20; i <= 12; i++) puts(ff_vk_ret2str(i));
    for (unsigned i = 0; i < 40; i++) {
        puts(ff_vk_ret2str(-1000000000 - (int)i * 1000));
        puts(ff_vk_ret2str(1000000000 + (int)i * 1000));
    }
    puts(ff_vk_ret2str(VK_ERROR_INVALID_DRM_FORMAT_MODIFIER_PLANE_LAYOUT_EXT));
    puts(ff_vk_ret2str(VK_ERROR_VIDEO_PROFILE_CODEC_NOT_SUPPORTED_KHR));
    puts(ff_vk_ret2str(VK_OPERATION_DEFERRED_KHR));
    for (unsigned i = 0; i < 65536; i++) num(ff_vk_map_usage_to_feats(i | (i << 16)));
    for (unsigned bit = 0; bit < 64; bit++) {
        uint64_t feature = UINT64_C(1) << bit;
        num(ff_vk_map_feats_to_usage(feature)); num(ff_vk_map_feats_to_usage(~feature));
    }
    for (unsigned r = 0; r < 5; r++) {
        require(!probe(0, r, 0)); require(!probe(FF_VK_EXT_HOST_IMAGE_COPY, r, 0));
        require(!probe(all, r, 0));
    }
    return ferror(stdout);
}
