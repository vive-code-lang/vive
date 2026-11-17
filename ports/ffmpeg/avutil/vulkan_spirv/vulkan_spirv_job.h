/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VULKAN_SPIRV_JOB_H
#define VIVE_VULKAN_SPIRV_JOB_H
#include "vive_vulkan_spirv.h"
#include "libavutil/avassert.h"
#define VKSP_WORD(p) ((uint64_t)(uintptr_t)(p))
#define VKSP_PTR(p) ((void *)(uintptr_t)(p))
typedef struct VkSPJob {
    FFVulkanContext *context;
    FFVkSPIRVCompiler *compiler;
    FFVulkanShader *shader;
    uint8_t **bytes;
    size_t *size;
    const char *entry;
    void **owner;
} VkSPJob;
#define VKSP_COMPILE_PARAMETERS FFVulkanContext *s, FFVkSPIRVCompiler *compiler, FFVulkanShader *shader, \
                                uint8_t **data, size_t *size, const char *entry, void **owner
#define VKSP_COMPILE(worker, job) do { \
    uint64_t result; \
    av_assert0(worker(VKSP_WORD(job), VKSP_WORD(owner), shader->stage, s->extensions, FF_VK_EXT_DEBUG_UTILS, \
                      FF_VK_EXT_RELAXED_EXTENDED_INSTR, AVERROR(EINVAL), AVERROR(ENOMEM), &result)); \
    return (int)result; \
} while (0)
#endif
