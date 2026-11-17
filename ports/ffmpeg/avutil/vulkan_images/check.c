/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/hwcontext_vulkan.h"
#include "libavutil/vulkan.h"
#include "libavutil/mem.h"
static unsigned calls, fail, serial;
static int refuse_dep;
static void num(uint64_t x) { fwrite(&x, sizeof(x), 1, stdout); }
static void require(int ok) { if (!ok) abort(); }
#ifdef VKI_TEST_ALLOC
void *vki_test_realloc(void *p, unsigned *size, size_t min);
void *vki_test_realloc(void *p, unsigned *size, size_t min)
{
    if (refuse_dep) return NULL;
    return av_fast_realloc(p, size, min);
}
#endif
static VkResult VKAPI_CALL create(VkDevice d, const VkImageViewCreateInfo *v,
                                  const VkAllocationCallbacks *alloc, VkImageView *out)
{
    (void)d; (void)alloc; const VkImageViewUsageCreateInfo *u = v->pNext;
    require(v->sType == VK_STRUCTURE_TYPE_IMAGE_VIEW_CREATE_INFO && u && u->sType == VK_STRUCTURE_TYPE_IMAGE_VIEW_USAGE_CREATE_INFO);
    num((uintptr_t)v->image); num(v->format); num(v->viewType); num(u->usage);
    num(v->components.r); num(v->components.g); num(v->components.b); num(v->components.a);
    num(v->subresourceRange.aspectMask); num(v->subresourceRange.levelCount); num(v->subresourceRange.layerCount);
    if (++calls == fail) return VK_ERROR_DEVICE_LOST;
    *out = (VkImageView)(uintptr_t)(++serial); return VK_SUCCESS;
}
static void VKAPI_CALL destroy(VkDevice d, VkImageView view, const VkAllocationCallbacks *alloc)
{
    (void)d; (void)alloc; num((uintptr_t)view);
}
static void barriers(FFVulkanContext *s, AVFrame *f)
{
    FFVkExecContext e = {0}; AVVkFrame *vf = (void *)f->data[0];
    AVFrame other = {0}; AVFrame *deps[] = {&other, f, f};
    uint8_t update[] = {0, 0, 1}; VkAccessFlagBits access[] = {0, 4, 8};
    VkImageLayout layout[] = {0, 3, 5}; uint32_t queue[] = {0, 7, 11};
    e.frame_deps = deps; e.nb_frame_deps = 3; e.frame_update = update;
    e.access_dst = access; e.layout_dst = layout; e.queue_family_dst = queue;
    for (int i = 0; i < 3; i++) {
        vf->img[i] = (VkImage)(uintptr_t)(17+i); vf->access[i] = 32U << i;
        vf->layout[i] = i + 3; vf->queue_family[i] = i + 7;
    }
    for (int cached = 0; cached < 2; cached++) {
        VkImageMemoryBarrier2 bar[8] = {0}; int n = 2; update[1] = cached;
        ff_vk_frame_barrier(s, &e, f, bar, &n, 1ULL << 37, 1ULL << 40, 128, VK_IMAGE_LAYOUT_GENERAL, 19);
        num(n);
        for (int i = 2; i < n; i++) {
            num(bar[i].sType); num(bar[i].srcStageMask); num(bar[i].dstStageMask);
            num(bar[i].srcAccessMask); num(bar[i].dstAccessMask);
            num(bar[i].oldLayout); num(bar[i].newLayout); num(bar[i].srcQueueFamilyIndex); num(bar[i].dstQueueFamilyIndex);
            num((uintptr_t)bar[i].image); num(bar[i].subresourceRange.aspectMask);
        }
        num(access[1]); num(layout[1]); num(queue[1]); num(update[1]);
    }
}
int main(int argc, char **argv)
{
    FFVulkanContext s = {0}; AVVulkanDeviceContext device = {0}; AVVulkanFramesContext vk = {0};
    AVHWFramesContext frames = { .hwctx = &vk }; AVBufferRef ref = { .data = (uint8_t *)&frames };
    AVVkFrame vf = {0}; AVFrame f = { .hw_frames_ctx = &ref }; f.data[0] = (uint8_t *)&vf;
    s.hwctx = &device; s.vkfn.CreateImageView = create; s.vkfn.DestroyImageView = destroy;
    vk.usage = VK_IMAGE_USAGE_STORAGE_BIT | VK_IMAGE_USAGE_SAMPLED_BIT | VK_IMAGE_USAGE_VIDEO_DECODE_DST_BIT_KHR;
    av_log_set_level(AV_LOG_QUIET);
#ifdef VKI_TEST_ALLOC
    if (argc == 2 && !strcmp(argv[1], "--fail-dep")) {
        FFVkExecContext e = {0}; VkImageView views[AV_NUM_DATA_POINTERS] = {0};
        frames.sw_format = AV_PIX_FMT_NV12; vf.img[0] = (VkImage)(uintptr_t)17;
        refuse_dep = 1;
        int rc = ff_vk_create_imageviews(&s, &e, views, &f, FF_VK_REP_UINT);
        require(rc == AVERROR(ENOMEM) && !views[0] && !e.nb_buf_deps); return 0;
    }
#endif
    for (int fmt = -1; fmt <= AV_PIX_FMT_NB; fmt++) {
        frames.sw_format = fmt; num(ff_vk_mt_is_np_rgb(fmt));
        for (int inv = 0; inv <= 1; inv++) {
            int lut[4]; ff_vk_set_perm(fmt,lut,inv); for (int j = 0; j < 4; j++) num(lut[j]);
        }
        int planes = av_pix_fmt_count_planes(fmt);
        for (int mode = 0; mode < 4; mode++) {
            const char *name = ff_vk_shader_rep_fmt(fmt, mode); puts(name ? name : "(none)");
            if (planes <= 0 || !av_vkfmt_from_pixfmt(fmt)) continue;
            for (int separate = 0; separate <= 1; separate++) {
                memset(vf.img, 0, sizeof(vf.img));
                for (int j = 0; j < (separate ? planes : 1); j++) vf.img[j] = (VkImage)(uintptr_t)(9+j);
                for (int j = 0; j < planes && (j < 3 || separate); j++) {
                    VkImageView h = 0; VkImageAspectFlags aspect = 0xdead;
                    num(ff_vk_aspect_flag(&f,j)); num(ff_vk_create_imageview(&s,&h,&aspect,&f,j,mode));
                    num((uintptr_t)h); num(aspect);
                }
            }
        }
    }
    frames.sw_format = AV_PIX_FMT_YUV420P;
    for (int i = 0; i < 3; i++) vf.img[i] = (VkImage)(uintptr_t)(21+i);
    vf.img[3] = VK_NULL_HANDLE;
    for (int i = 0; i <= 3; i++) {
        FFVkExecContext e = {0}; VkImageView h[AV_NUM_DATA_POINTERS] = {0};
        calls = 0; fail = i; num(ff_vk_create_imageviews(&s,&e,h,&f,FF_VK_REP_UINT));
        num(e.nb_buf_deps); for (int j = 0; j < 3; j++) num((uintptr_t)h[j]);
        ff_vk_exec_discard_deps(&s,&e); av_free(e.buf_deps);
    }
    barriers(&s,&f); return ferror(stdout);
}
