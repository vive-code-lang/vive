/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdlib.h>
#ifndef VIVE_VK_BACKEND_SOURCE
#define VIVE_VK_BACKEND_SOURCE "libavutil/hwcontext_vulkan.c"
#endif
#include VIVE_VK_BACKEND_SOURCE

#define REQUIRE(expr) do { if (!(expr)) { fprintf(stderr, "line %d: %s\n", __LINE__, #expr); abort(); } } while (0)
static void number(uint32_t word) { REQUIRE(fwrite(&word,sizeof(word),1,stdout) == 1); }
static uint32_t total, published, scenario;
static int video_enabled;
static VKAPI_ATTR void VKAPI_CALL count_families(VkPhysicalDevice device, uint32_t *n, VkQueueFamilyProperties *p)
{
    REQUIRE(!p); *n = total;
}
static VKAPI_ATTR void VKAPI_CALL read_families(VkPhysicalDevice device, uint32_t *n, VkQueueFamilyProperties2 *p)
{
    static const VkQueueFlags flags[] = {
        VK_QUEUE_GRAPHICS_BIT | VK_QUEUE_COMPUTE_BIT, VK_QUEUE_TRANSFER_BIT,
        VK_QUEUE_VIDEO_ENCODE_BIT_KHR | VK_QUEUE_VIDEO_DECODE_BIT_KHR, VK_QUEUE_COMPUTE_BIT,
        VK_QUEUE_GRAPHICS_BIT | VK_QUEUE_VIDEO_DECODE_BIT_KHR, VK_QUEUE_VIDEO_ENCODE_BIT_KHR,
        VK_QUEUE_GRAPHICS_BIT | VK_QUEUE_COMPUTE_BIT | VK_QUEUE_TRANSFER_BIT |
            VK_QUEUE_VIDEO_ENCODE_BIT_KHR | VK_QUEUE_VIDEO_DECODE_BIT_KHR,
        VK_QUEUE_PROTECTED_BIT | VK_QUEUE_OPTICAL_FLOW_BIT_NV,
    };
    static const VkVideoCodecOperationFlagsKHR codecs[] = {
        VK_VIDEO_CODEC_OPERATION_ENCODE_H264_BIT_KHR | VK_VIDEO_CODEC_OPERATION_DECODE_H264_BIT_KHR,
        VK_VIDEO_CODEC_OPERATION_DECODE_H265_BIT_KHR | VK_VIDEO_CODEC_OPERATION_DECODE_AV1_BIT_KHR,
        VK_VIDEO_CODEC_OPERATION_ENCODE_H265_BIT_KHR, 0, UINT32_MAX,
    };
    REQUIRE(*n == total); *n = published;
    for (unsigned i=0; i<*n; i++) {
        VkQueueFamilyVideoPropertiesKHR *video = p[i].pNext;
        REQUIRE(p[i].sType == VK_STRUCTURE_TYPE_QUEUE_FAMILY_PROPERTIES_2 && !!video == video_enabled);
        uint32_t k = scenario % 3 == 0 ? scenario : i + scenario;
        p[i].queueFamilyProperties = (VkQueueFamilyProperties){
            .queueFlags = flags[k % FF_ARRAY_ELEMS(flags)], .queueCount=1 + (i + scenario) % 7,
            .timestampValidBits = 40 + i,
        };
        if (video) {
            REQUIRE(video->sType == VK_STRUCTURE_TYPE_QUEUE_FAMILY_VIDEO_PROPERTIES_KHR);
            video->videoCodecOperations = codecs[(i + scenario) % FF_ARRAY_ELEMS(codecs)];
        }
    }
}

int main(void)
{
    unsigned runs = 0;
    av_log_set_level(AV_LOG_QUIET);
    for (scenario=0; scenario<18; scenario++) for (unsigned variant=0; variant<2; variant++)
        for (video_enabled=0; video_enabled<2; video_enabled++) for (unsigned limits=0; limits<4; limits++) {
            VulkanDevicePriv priv = { 0 };
            AVHWDeviceContext dev = { .hwctx = &priv };
            VkDeviceCreateInfo info = { .sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO };
            total = scenario == 0 ? 0 : 1 + (scenario % 8);
            published = total > 1 && variant ? total - 1 : total;
            priv.vkctx.vkfn.GetPhysicalDeviceQueueFamilyProperties = count_families;
            priv.vkctx.vkfn.GetPhysicalDeviceQueueFamilyProperties2 = read_families;
            if (video_enabled) priv.vkctx.extensions = FF_VK_EXT_VIDEO_QUEUE;
            priv.limit_queues = limits == 3 ? 2 : limits == 2 ? 1 : 0;
            priv.dprops.driverID = limits == 1 || limits == 3 ? VK_DRIVER_ID_NVIDIA_PROPRIETARY : VK_DRIVER_ID_MESA_LLVMPIPE;
            int ret = setup_queue_families(&dev, &info);
            number(ret);
            if (ret < 0) { REQUIRE(total == 0); continue; }
            number(priv.p.nb_qf); number(info.queueCreateInfoCount);
            for (int i=0; i<priv.p.nb_qf; i++) {
                const AVVulkanDeviceQueueFamily *q = &priv.p.qf[i];
                number(q->idx); number(q->num); number(q->flags); number(q->video_caps);
            }
            for (uint32_t i=0; i<info.queueCreateInfoCount; i++) {
                const VkDeviceQueueCreateInfo *q = &info.pQueueCreateInfos[i];
                REQUIRE(q->sType == VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO);
                number(q->queueFamilyIndex); number(q->queueCount);
                for (uint32_t j=0; j<q->queueCount; j++) REQUIRE(q->pQueuePriorities[j] == 1.0f);
                av_free((void *)q->pQueuePriorities);
            }
#if FF_API_VULKAN_FIXED_QUEUES
FF_DISABLE_DEPRECATION_WARNINGS
            number(priv.p.queue_family_index); number(priv.p.nb_graphics_queues);
            number(priv.p.queue_family_comp_index); number(priv.p.nb_comp_queues);
            number(priv.p.queue_family_tx_index); number(priv.p.nb_tx_queues);
            number(priv.p.queue_family_encode_index); number(priv.p.nb_encode_queues);
            number(priv.p.queue_family_decode_index); number(priv.p.nb_decode_queues);
FF_ENABLE_DEPRECATION_WARNINGS
#endif
            av_free((void *)info.pQueueCreateInfos); runs++;
        }
    fprintf(stderr,"%u successful queue configurations\n",runs);
    return 0;
}
