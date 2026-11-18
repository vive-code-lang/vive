/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vk_hwfeature_api.h>
typedef struct FFVKHWFeature {
    size_t offset;
    FFVulkanExtensions flag;
    VkStructureType tag;
} FFVKHWFeature;
#include <vk_hwfeature_catalog.h>
bool ff_vkhwd_feature_head(uint64_t storage, uint64_t *head)
{
    VulkanDeviceFeatures *f=(VulkanDeviceFeatures *)(uintptr_t)storage;
    f->device=(VkPhysicalDeviceFeatures2){ .sType=VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2 };
    *head=(uintptr_t)&f->device; return true;
}
bool ff_vkhwd_feature_row(uint64_t i, uint64_t *offset, uint64_t *flag, uint64_t *tag)
{
    *offset=ff_vkhwd_chain[i].offset; *flag=ff_vkhwd_chain[i].flag; *tag=ff_vkhwd_chain[i].tag; return true;
}
bool ff_vkhwd_attach(uint64_t storage, uint64_t tail, uint64_t offset, uint64_t tag, uint64_t *selected)
{
    VkBaseOutStructure *node=(VkBaseOutStructure *)((uint8_t *)(uintptr_t)storage+offset);
    node->sType=(VkStructureType)tag; ((VkBaseOutStructure *)(uintptr_t)tail)->pNext=node;
    *selected=(uintptr_t)node; return true;
}
bool ff_vkhwd_next(uint64_t node, uint64_t *after)
{
    *after=(uintptr_t)((VkBaseOutStructure *)(uintptr_t)node)->pNext; return true;
}
bool ff_vkhwd_copy_field(uint64_t dst, uint64_t src, uint64_t i)
{
    size_t offset=ff_vkhwd_fields[i];
    memcpy((uint8_t *)(uintptr_t)dst+offset,(const uint8_t *)(uintptr_t)src+offset,sizeof(VkBool32)); return true;
}
static void device_features_init(AVHWDeviceContext *ctx, VulkanDeviceFeatures *feats)
{
    const VulkanDevicePriv *p=ctx->hwctx;
    av_assert0(vive_vkhwd_chain((uintptr_t)feats,p->vkctx.extensions,FF_VK_EXT_NO_FLAG,FF_ARRAY_ELEMS(ff_vkhwd_chain)));
}
static void device_features_copy_needed(VulkanDeviceFeatures *dst,VulkanDeviceFeatures *src)
{
    av_assert0(vive_vkhwd_needed((uintptr_t)dst,(uintptr_t)src,FF_ARRAY_ELEMS(ff_vkhwd_fields)));
}
