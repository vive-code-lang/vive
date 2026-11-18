/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <dlfcn.h>
#include <errno.h>
#include "libavutil/mem.h"
#include "libavutil/thread.h"

#define REQUIRE(x) do { if (!(x)) { fprintf(stderr, "line %d: %s\n", __LINE__, #x); abort(); } } while (0)

static unsigned alloc_call, fail_alloc, mutex_call, fail_mutex, nmutex, released, bad_destroy;
static unsigned lock_calls, unlock_calls, close_calls, destroy_trace;
static struct { pthread_mutex_t *address; unsigned held, destroyed; } mutexes[16];

static void *array(size_t n, size_t size)
{
    return ++alloc_call == fail_alloc ? NULL : av_malloc_array(n, size);
}

static void *zero_array(size_t n, size_t size)
{
    return ++alloc_call == fail_alloc ? NULL : av_calloc(n, size);
}

static int create_mutex(pthread_mutex_t *mutex, const pthread_mutexattr_t *attr)
{
    REQUIRE(!attr && nmutex < 16);
    if (++mutex_call == fail_mutex)
        return EAGAIN;
    mutexes[nmutex++].address = mutex;
    return 0;
}

static unsigned find_mutex(pthread_mutex_t *mutex)
{
    for (unsigned i = 0; i < nmutex; i++)
        if (mutexes[i].address == mutex)
            return i;
    return nmutex;
}

static int remove_mutex(pthread_mutex_t *mutex)
{
    unsigned i = find_mutex(mutex);
    if (i == nmutex || mutexes[i].destroyed) {
        bad_destroy++;
        return EINVAL;
    }
    REQUIRE(!mutexes[i].held);
    mutexes[i].destroyed = 1;
    released++;
    return 0;
}

static int acquire_mutex(pthread_mutex_t *mutex)
{
    unsigned i = find_mutex(mutex);
    REQUIRE(i < nmutex && !mutexes[i].held && !mutexes[i].destroyed);
    mutexes[i].held = 1;
    lock_calls++;
    return 0;
}

static int release_mutex(pthread_mutex_t *mutex)
{
    unsigned i = find_mutex(mutex);
    REQUIRE(i < nmutex && mutexes[i].held);
    mutexes[i].held = 0;
    unlock_calls++;
    return 0;
}

static int close_loader(void *handle)
{
    REQUIRE(handle == (void *)(uintptr_t)4);
    close_calls++;
    destroy_trace = 10 * destroy_trace + 4;
    return 0;
}

#define av_malloc_array array
#define av_calloc zero_array
#define pthread_mutex_init create_mutex
#define pthread_mutex_destroy remove_mutex
#define pthread_mutex_lock acquire_mutex
#define pthread_mutex_unlock release_mutex
#define dlclose close_loader
#include VIVE_VK_BACKEND_SOURCE
#undef av_malloc_array
#undef av_calloc

static unsigned nfamily, memory_reads, video, missing_proc;

static VKAPI_ATTR void VKAPI_CALL props(VkPhysicalDevice device, VkPhysicalDeviceProperties2 *p)
{
    REQUIRE(p->sType == VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2);
    strcpy(p->properties.deviceName, "mock");
    for (VkBaseOutStructure *next = p->pNext; next; next = next->pNext)
        if (next->sType == VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_HOST_IMAGE_COPY_PROPERTIES_EXT) {
            VkPhysicalDeviceHostImageCopyPropertiesEXT *copy = (void *)next;
            copy->copySrcLayoutCount = copy->copyDstLayoutCount = 0;
        }
}

static VKAPI_ATTR void VKAPI_CALL features(VkPhysicalDevice device, VkPhysicalDeviceFeatures2 *p)
{
    REQUIRE(p->sType == VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2);
}

static VKAPI_ATTR void VKAPI_CALL memory(VkPhysicalDevice device, VkPhysicalDeviceMemoryProperties *p)
{
    p->memoryTypeCount = 1;
    memory_reads++;
}

static VKAPI_ATTR void VKAPI_CALL semaphore(VkPhysicalDevice device,
        const VkPhysicalDeviceExternalSemaphoreInfo *info, VkExternalSemaphoreProperties *p)
{
    REQUIRE(info->sType == VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_EXTERNAL_SEMAPHORE_INFO);
    REQUIRE(info->handleType == VK_EXTERNAL_SEMAPHORE_HANDLE_TYPE_OPAQUE_FD_BIT);
    REQUIRE(p->sType == VK_STRUCTURE_TYPE_EXTERNAL_SEMAPHORE_PROPERTIES);
    p->exportFromImportedHandleTypes = info->handleType;
}

static VKAPI_ATTR void VKAPI_CALL families(VkPhysicalDevice device, uint32_t *n, VkQueueFamilyProperties *p)
{
    REQUIRE(!p);
    *n = nfamily;
}

static VKAPI_ATTR void VKAPI_CALL families2(VkPhysicalDevice device, uint32_t *n, VkQueueFamilyProperties2 *p)
{
    if (!p) { *n = nfamily; return; }
    REQUIRE(*n == nfamily);
    for (uint32_t i = 0; i < *n; i++) {
        unsigned saw_video = 0;
        REQUIRE(p[i].sType == VK_STRUCTURE_TYPE_QUEUE_FAMILY_PROPERTIES_2);
        p[i].queueFamilyProperties.queueCount = i + 1;
        for (VkBaseOutStructure *v = p[i].pNext; v; v = v->pNext)
            if (v->sType == VK_STRUCTURE_TYPE_QUEUE_FAMILY_VIDEO_PROPERTIES_KHR) {
                ((VkQueueFamilyVideoPropertiesKHR *)v)->videoCodecOperations = 1u << i;
                saw_video++;
            }
        REQUIRE(saw_video == video);
    }
}

static VKAPI_ATTR void VKAPI_CALL unused_proc(void) { REQUIRE(0); }

static VKAPI_ATTR PFN_vkVoidFunction VKAPI_CALL instance_proc(VkInstance, const char *);
static VKAPI_ATTR PFN_vkVoidFunction VKAPI_CALL device_proc(VkDevice device, const char *name)
{
    return instance_proc(NULL, name);
}

static VKAPI_ATTR PFN_vkVoidFunction VKAPI_CALL instance_proc(VkInstance instance, const char *name)
{
    if (missing_proc && strstr(name, "GetMemoryHostPointerProperties")) return NULL;
    if (!strcmp(name, "vkGetDeviceProcAddr")) return (PFN_vkVoidFunction)device_proc;
    if (!strcmp(name, "vkGetPhysicalDeviceProperties2")) return (PFN_vkVoidFunction)props;
    if (!strcmp(name, "vkGetPhysicalDeviceFeatures2")) return (PFN_vkVoidFunction)features;
    if (!strcmp(name, "vkGetPhysicalDeviceMemoryProperties")) return (PFN_vkVoidFunction)memory;
    if (!strcmp(name, "vkGetPhysicalDeviceExternalSemaphoreProperties")) return (PFN_vkVoidFunction)semaphore;
    if (!strcmp(name, "vkGetPhysicalDeviceQueueFamilyProperties")) return (PFN_vkVoidFunction)families;
    if (!strcmp(name, "vkGetPhysicalDeviceQueueFamilyProperties2")) return (PFN_vkVoidFunction)families2;
    return unused_proc;
}

static void custom_lock(AVHWDeviceContext *device, uint32_t family, uint32_t index) {}
static void custom_unlock(AVHWDeviceContext *device, uint32_t family, uint32_t index) {}

FF_DISABLE_DEPRECATION_WARNINGS
static void scenario(unsigned k)
{
    VulkanDevicePriv p = {0};
    AVHWDeviceContext ctx = { .hwctx = &p };
    const char *extensions[] = {"unknown", VK_EXT_EXTERNAL_MEMORY_HOST_EXTENSION_NAME,
                                VK_EXT_HOST_IMAGE_COPY_EXTENSION_NAME, VK_KHR_VIDEO_QUEUE_EXTENSION_NAME};
    AVVulkanDeviceContext *v = &p.p;
    memset(mutexes, 0, sizeof(mutexes));
    alloc_call = mutex_call = nmutex = released = bad_destroy = lock_calls = unlock_calls = memory_reads = 0;
    nfamily = k == 2 ? 0 : 3;
    fail_alloc = k >= 10 && k <= 15 ? k - 9 : 0;
    fail_mutex = k >= 16 && k <= 21 ? k - 15 : 0;
    missing_proc = k == 1;
    video = k % 2 == 0;
    v->enabled_dev_extensions = extensions;
    v->nb_enabled_dev_extensions = 3 + video;
    v->get_proc_addr = instance_proc;
    p.vkctx.extensions = FF_VK_EXT_NO_FLAG;
    v->queue_family_index = v->queue_family_comp_index = 1;
    v->queue_family_tx_index = 0;
    v->queue_family_decode_index = 2;
    v->queue_family_encode_index = -1;
    v->nb_graphics_queues = v->nb_comp_queues = v->nb_tx_queues = v->nb_decode_queues = 1;
    if (k == 3) v->queue_family_comp_index = -1;
    if (k == 4) v->queue_family_tx_index = -1;
    if (k == 5) v->queue_family_index = nfamily;
    if (k == 6) v->queue_family_decode_index = nfamily;
    if (k == 7) v->lock_queue = custom_lock;
    if (k == 8) v->unlock_queue = custom_unlock;
    if (k == 22 || k == 23) {
        v->nb_qf = 4;
        v->qf[0] = (AVVulkanDeviceQueueFamily){ .idx=1, .num=2, .flags=VK_QUEUE_COMPUTE_BIT };
        v->qf[1] = (AVVulkanDeviceQueueFamily){ .idx=2, .num=3, .flags=VK_QUEUE_VIDEO_DECODE_BIT_KHR };
        v->qf[2] = (AVVulkanDeviceQueueFamily){ .idx=2, .num=3, .flags=VK_QUEUE_VIDEO_ENCODE_BIT_KHR, .video_caps=42 };
        v->qf[3] = (AVVulkanDeviceQueueFamily){ .idx=0, .num=1, .flags=VK_QUEUE_TRANSFER_BIT };
    }
    if (k == 24) v->nb_graphics_queues = 0;
    int expected = missing_proc || !nfamily ? AVERROR_EXTERNAL : k >= 3 && k <= 6 ? AVERROR(EINVAL) :
                   fail_alloc ? AVERROR(ENOMEM) : fail_mutex ? AVERROR(EAGAIN) : 0;
    int status = vulkan_device_init(&ctx);
    REQUIRE(status == expected);
    REQUIRE((p.vkctx.extensions & FF_VK_EXT_EXTERNAL_HOST_MEMORY) &&
            !!(p.vkctx.extensions & FF_VK_EXT_VIDEO_QUEUE) == video);
    if (!status) {
        REQUIRE(memory_reads == 3 && p.nb_img_qfs == 3 && p.compute_qf && p.transfer_qf);
        REQUIRE(p.compute_qf->idx == 1 && p.transfer_qf->idx == 0);
        REQUIRE(nmutex == 6 && p.ext_sem_props_opaque.exportFromImportedHandleTypes);
        REQUIRE(p.img_qfs[0] == 1 && p.img_qfs[1] == (k == 22 || k == 23 ? 2 : 0));
        if (k == 22 || k == 23) {
            REQUIRE(v->qf[1].video_caps == (video ? 4 : 0));
            REQUIRE(v->qf[2].video_caps == 42);
        } else {
            REQUIRE(v->nb_qf == 4 && v->qf[3].video_caps == (video ? 4 : 0));
        }
        REQUIRE((v->lock_queue == custom_lock) == (k == 7));
        REQUIRE((v->unlock_queue == custom_unlock) == (k == 8));
        if (k != 7 && k != 8) {
            v->lock_queue(&ctx, 2, 2);
            REQUIRE(mutexes[5].held);
            v->unlock_queue(&ctx, 2, 2);
            REQUIRE(lock_calls == 1 && unlock_calls == 1);
        }
    }
    printf("%u %d %u %u %u %u %u\n", k, status, alloc_call, nmutex, p.nb_img_qfs, memory_reads, v->nb_qf);
    vulkan_device_uninit(&ctx);
    REQUIRE(!p.qf_mutex);
#ifdef VIVE_DS_CHECKED
    REQUIRE(!bad_destroy && released == nmutex && p.nb_tot_qfs == 0);
#endif
}
FF_ENABLE_DEPRECATION_WARNINGS

static VKAPI_ATTR void VKAPI_CALL destroy_device(VkDevice d, const VkAllocationCallbacks *a)
{
    REQUIRE((uintptr_t)d == 1 && !a);
    destroy_trace = destroy_trace * 10 + 1;
}
static VKAPI_ATTR void VKAPI_CALL destroy_debug(VkInstance i, VkDebugUtilsMessengerEXT d, const VkAllocationCallbacks *a)
{
    REQUIRE((uintptr_t)d == 2 && !a);
    destroy_trace = destroy_trace * 10 + 2;
}
static VKAPI_ATTR void VKAPI_CALL destroy_instance(VkInstance i, const VkAllocationCallbacks *a)
{
    REQUIRE((uintptr_t)i == 3 && !a);
    destroy_trace = destroy_trace * 10 + 3;
}

static const char **owned_names(void)
{
    const char **names = av_malloc_array(2, sizeof(*names));
    REQUIRE(names && (names[0] = av_strdup("one")) && (names[1] = av_strdup("two")));
    return names;
}

static void release_owned(unsigned mask)
{
    VulkanDevicePriv p = {0};
    AVHWDeviceContext ctx = { .hwctx=&p };
    FFVulkanFunctions *vk = &p.vkctx.vkfn;
    unsigned expected = 0;
    vk->DestroyDevice = destroy_device;
    vk->DestroyDebugUtilsMessengerEXT = destroy_debug;
    vk->DestroyInstance = destroy_instance;
    destroy_trace = close_calls = 0;
    if (mask & 1) { p.p.act_dev=(VkDevice)(uintptr_t)1; expected=1; }
    if (mask & 2) { p.debug_ctx=(VkDebugUtilsMessengerEXT)(uintptr_t)2; expected=expected*10+2; }
    if (mask & 4) { p.p.inst=(VkInstance)(uintptr_t)3; expected=expected*10+3; }
    if (mask & 8) { p.libvulkan=(void *)(uintptr_t)4; expected=expected*10+4; }
    if (mask & 1) { p.p.enabled_inst_extensions=owned_names(); p.p.nb_enabled_inst_extensions=2; }
    if (mask & 2) { p.p.enabled_dev_extensions=owned_names(); p.p.nb_enabled_dev_extensions=2; }
    vulkan_device_free(&ctx);
    REQUIRE(destroy_trace == expected && close_calls == !!(mask & 8));
    printf("release %u %u\n", mask, destroy_trace);
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned i=0; i<25; i++) scenario(i);
    for (unsigned i=0; i<16; i++) release_owned(i);
    return 0;
}
