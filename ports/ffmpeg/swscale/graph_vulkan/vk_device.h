/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_graph_vulkan.h>

typedef struct DeviceImport {
    SwsContext *sws;
    AVBufferRef *device;
    FFVulkanOpsCtx *next;
    int err;
} DeviceImport;

bool ff_vive_sws_vk_device_step(uint64_t state, uint64_t step)
{
    DeviceImport *i = (DeviceImport *)(uintptr_t)state;
    SwsInternal *c = sws_internal(i->sws);
    FFVulkanOpsCtx *s = i->next;
    switch (step) {
    case 0:
        i->next = av_refstruct_alloc_ext(sizeof(*s), 0, NULL, ff_sws_vk_uninit);
        if (!i->next) i->err = AVERROR(ENOMEM);
        break;
    case 1:
        i->err = ff_vk_init(&s->vkctx, i->sws, i->device, NULL);
        if (i->err >= 0) {
            s->copy_image = (PFN_vkCmdCopyImage)s->vkctx.vkfn.GetDeviceProcAddr(
                s->vkctx.hwctx->act_dev, "vkCmdCopyImage");
        }
        break;
    case 2:
        s->qf = ff_vk_qf_find(&s->vkctx, VK_QUEUE_COMPUTE_BIT, 0);
        if (!s->qf) {
            av_log(i->sws, AV_LOG_ERROR, "Device has no compute queues\n");
            i->err = AVERROR(ENOTSUP);
        }
        break;
#if CONFIG_LIBSHADERC || CONFIG_LIBGLSLANG
    case 3:
        s->spvc = ff_vk_spirv_init();
        if (!s->spvc) i->err = AVERROR(ENOMEM);
        break;
#endif
    case 4:
        for (int f = 0; f < FF_ARRAY_ELEMS(c->graph); f++)
            ff_sws_graph_free(&c->graph[f]);
        av_refstruct_unref(&c->hw_priv);
        c->hw_priv = i->next;
        i->next = NULL;
        break;
    case 5:
        av_refstruct_unref(&i->next);
        return true;
    }
    return i->err >= 0;
}

int ff_sws_vk_init(SwsContext *sws, AVBufferRef *dev_ref)
{
    const FFVulkanOpsCtx *old = sws_internal(sws)->hw_priv;
    DeviceImport i = { .sws = sws, .device = dev_ref };
    bool same = old && old->vkctx.device_ref && old->vkctx.device_ref->data == dev_ref->data;
    vive_sws_vk_device((uintptr_t)&i, same, CONFIG_LIBSHADERC || CONFIG_LIBGLSLANG);
    return i.err;
}
