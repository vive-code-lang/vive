/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include "libavutil/vulkan.h"
#include "libavutil/mem.h"
static void num(uint64_t v) { fwrite(&v,sizeof(v),1,stdout); }
int main(void)
{
    AVBufferRef *device = NULL, *frames = NULL; FFVulkanContext s; AVFrame *f = av_frame_alloc();
    if (!f || av_hwdevice_ctx_create(&device,AV_HWDEVICE_TYPE_VULKAN,NULL,NULL,0) < 0) return 1;
    frames = av_hwframe_ctx_alloc(device); if (!frames) return 1;
    AVHWFramesContext *ctx = (void *)frames->data;
    ctx->format = AV_PIX_FMT_VULKAN; ctx->sw_format = AV_PIX_FMT_NV12; ctx->width = 64; ctx->height = 32;
    if (av_hwframe_ctx_init(frames) < 0 || av_hwframe_get_buffer(frames,f,0) < 0 || ff_vk_init(&s,NULL,NULL,frames) < 0) return 1;
    int success = 0;
    for (int rep = 0; rep < 4; rep++) {
        FFVkExecContext e = {0}; VkImageView views[AV_NUM_DATA_POINTERS] = {0};
        for (int i = 0; i < 2; i++) {
            VkImageAspectFlags aspect = 0; VkImageView view = VK_NULL_HANDLE;
            int rc = ff_vk_create_imageview(&s,&view,&aspect,f,i,rep); num(rc); num(aspect);
            if (!rc) { success++; s.vkfn.DestroyImageView(s.hwctx->act_dev,view,s.hwctx->alloc); }
        }
        int rc = ff_vk_create_imageviews(&s,&e,views,f,rep); num(rc); num(e.nb_buf_deps);
        if (rc >= 0) for (int i = 0; i < 2; i++) num(views[i] != VK_NULL_HANDLE);
        ff_vk_exec_discard_deps(&s,&e); av_free(e.buf_deps);
    }
    num(success); ff_vk_uninit(&s); av_frame_free(&f); av_buffer_unref(&frames); av_buffer_unref(&device);
    return !success || ferror(stdout);
}
