/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include "libavutil/vulkan.h"
static void num(uint64_t v) { fwrite(&v, sizeof(v), 1, stdout); }
int main(void)
{
    AVBufferRef *dev = NULL, *frames = NULL;
    if (av_hwdevice_ctx_create(&dev, AV_HWDEVICE_TYPE_VULKAN, NULL, NULL, 0) < 0) return 1;
    frames = av_hwframe_ctx_alloc(dev);
    if (!frames) return 1;
    AVHWFramesContext *f = (void *)frames->data;
    f->width = 64; f->height = 32; f->format = AV_PIX_FMT_VULKAN; f->sw_format = AV_PIX_FMT_NV12;
    if (av_hwframe_ctx_init(frames) < 0) return 1;
    for (int i = 0; i < 2; i++) {
        FFVulkanContext s;
        if (ff_vk_init(&s, NULL, i ? NULL : dev, i ? frames : NULL) < 0) return 1;
        if (s.device != (void *)dev->data || (i && s.frames != f)) return 1;
        puts(s.props.properties.deviceName);
        num(s.props.properties.apiVersion); num(s.props.properties.deviceType);
        num(s.host_cached_flag); num(s.mprops.memoryTypeCount); num(s.nb_qfs); num(s.tot_nb_qfs);
        for (int j = 0; j < s.nb_qfs; j++) num(s.qfs[j]);
        for (int j = 0; j < s.tot_nb_qfs; j++) num(s.qf_props[j].queueFamilyProperties.queueFlags);
        num(av_buffer_get_ref_count(dev)); num(av_buffer_get_ref_count(frames));
        ff_vk_uninit(&s);
        num(av_buffer_get_ref_count(dev)); num(av_buffer_get_ref_count(frames));
    }
    av_buffer_unref(&frames); av_buffer_unref(&dev); return ferror(stdout);
}
