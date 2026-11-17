/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vulkan_spirv_job.h"
#include <vksp_glslang_catalog.h>
typedef struct VkGLJob {
    VkSPJob common;
    glslang_input_t input;
} VkGLJob;
static AVMutex glslc_mutex = AV_MUTEX_INITIALIZER;
static unsigned glslc_refcount;

static int glslc_shader_compile(VKSP_COMPILE_PARAMETERS)
{
    VkGLJob job = { .common = { s, compiler, shader, data, size, entry, owner } };
    VKSP_COMPILE(vive_vkgl_compile, &job);
}
static void glslc_shader_free(FFVkSPIRVCompiler *ctx, void **slot)
{
    av_assert0(vive_vkgl_free(VKSP_WORD(slot)));
}
static void glslc_uninit(FFVkSPIRVCompiler **slot)
{
    av_assert0(vive_vkgl_close(VKSP_WORD(slot)));
}
FFVkSPIRVCompiler *ff_vk_glslang_init(void)
{
    uint64_t compiler;
    av_assert0(vive_vkgl_open(&compiler));
    return VKSP_PTR(compiler);
}

bool ff_vkgl_shell(uint64_t *out)
{
    FFVkSPIRVCompiler *p = av_mallocz(sizeof(*p));
    if (p)
        *p = (FFVkSPIRVCompiler){ .compile_shader = glslc_shader_compile, .free_shader = glslc_shader_free,
                                  .uninit = glslc_uninit };
    *out = VKSP_WORD(p);
    return true;
}

bool ff_vkgl_drop(uint64_t p)
{
    av_free(VKSP_PTR(p));
    return true;
}

bool ff_vkgl_lock(void)
{
    ff_mutex_lock(&glslc_mutex);
    return true;
}

bool ff_vkgl_unlock(void)
{
    ff_mutex_unlock(&glslc_mutex);
    return true;
}

bool ff_vkgl_count(uint64_t *n)
{
    *n = glslc_refcount;
    return true;
}

bool ff_vkgl_set_count(uint64_t n)
{
    glslc_refcount = n;
    return true;
}

bool ff_vkgl_start(uint64_t *ok)
{
    *ok = glslang_initialize_process();
    return true;
}

bool ff_vkgl_stop(void)
{
    glslang_finalize_process();
    return true;
}

bool ff_vkgl_shader(uint64_t p, uint64_t row, uint64_t *result)
{
    VkGLJob *j = VKSP_PTR(p);
    j->input = (glslang_input_t){
        .language = GLSLANG_SOURCE_GLSL, .stage = vksp_glslang_stages[row],
        .client = GLSLANG_CLIENT_VULKAN, .target_language = GLSLANG_TARGET_SPV,
    #if GLSLANG_VERSION_MAJOR >= 12
        .client_version = GLSLANG_TARGET_VULKAN_1_3, .target_language_version = GLSLANG_TARGET_SPV_1_6,
    #else
        .client_version = GLSLANG_TARGET_VULKAN_1_2, .target_language_version = GLSLANG_TARGET_SPV_1_5,
    #endif
        .code = j->common.shader->src.str, .default_version = 460, .default_profile = GLSLANG_NO_PROFILE,
        .messages = GLSLANG_MSG_DEFAULT_BIT, .resource = &vksp_limits,
    };
    *result = VKSP_WORD(glslang_shader_create(&j->input));
    return true;
}

bool ff_vkgl_preprocess(uint64_t p, uint64_t shader, uint64_t *ok)
{
    VkGLJob *j = VKSP_PTR(p);
    *ok = glslang_shader_preprocess(VKSP_PTR(shader), &j->input);
    return true;
}

bool ff_vkgl_parse(uint64_t p, uint64_t shader, uint64_t *ok)
{
    VkGLJob *j = VKSP_PTR(p);
    *ok = glslang_shader_parse(VKSP_PTR(shader), &j->input);
    return true;
}

bool ff_vkgl_program(uint64_t *program)
{
    *program = VKSP_WORD(glslang_program_create());
    return true;
}

bool ff_vkgl_attach(uint64_t program, uint64_t shader)
{
    glslang_program_add_shader(VKSP_PTR(program), VKSP_PTR(shader));
    return true;
}

bool ff_vkgl_link(uint64_t program, uint64_t *ok)
{
    *ok = glslang_program_link(VKSP_PTR(program), GLSLANG_MSG_SPV_RULES_BIT | GLSLANG_MSG_VULKAN_RULES_BIT);
    return true;
}

bool ff_vkgl_diagnostic(uint64_t p, uint64_t handle, uint64_t action)
{
    VkGLJob *j = VKSP_PTR(p);
    const char *info, *debug;
    static const char *const actions[] = { "preprocess", "parse", "link" };
    ff_vk_shader_print(j->common.context, j->common.shader, AV_LOG_WARNING);
    if (action == 2) {
        info = glslang_program_get_info_log(VKSP_PTR(handle));
        debug = glslang_program_get_info_debug_log(VKSP_PTR(handle));
    } else {
        info = glslang_shader_get_info_log(VKSP_PTR(handle));
        debug = glslang_shader_get_info_debug_log(VKSP_PTR(handle));
    }
    av_log(j->common.context, AV_LOG_ERROR, "Unable to %s shader: %s (%s)!\n", actions[action], info, debug);
    return true;
}

bool ff_vkgl_drop_shader(uint64_t p)
{
    glslang_shader_delete(VKSP_PTR(p));
    return true;
}

bool ff_vkgl_drop_program(uint64_t p)
{
    glslang_program_delete(VKSP_PTR(p));
    return true;
}

bool ff_vkgl_generate(uint64_t p, uint64_t handle, uint64_t symbols, uint64_t unoptimized, uint64_t nonsemantic, uint64_t *message)
{
    VkGLJob *j = VKSP_PTR(p);
    glslang_program_t *program = VKSP_PTR(handle);
    #if GLSLANG_VERSION_MAJOR >= 12
    glslang_spv_options_t options = {
        .generate_debug_info = symbols, .disable_optimizer = unoptimized,
        .emit_nonsemantic_shader_debug_info = nonsemantic, .emit_nonsemantic_shader_debug_source = nonsemantic,
        .strip_debug_info = !symbols, .validate = 1,
    };
    glslang_program_SPIRV_generate_with_options(program, j->input.stage, &options);
    #else
    glslang_program_SPIRV_generate(program, j->input.stage);
    #endif
    *message = VKSP_WORD(glslang_program_SPIRV_get_messages(program));
    return true;
}

bool ff_vkgl_listing(uint64_t p, uint64_t warning)
{
    VkGLJob *j = VKSP_PTR(p);
    ff_vk_shader_print(j->common.context, j->common.shader, warning ? AV_LOG_WARNING : AV_LOG_DEBUG);
    return true;
}

bool ff_vkgl_warning(uint64_t p, uint64_t text)
{
    VkGLJob *j = VKSP_PTR(p);
    av_log(j->common.context, AV_LOG_WARNING, "%s\n", (const char *)VKSP_PTR(text));
    return true;
}

bool ff_vkgl_publish(uint64_t p, uint64_t handle)
{
    VkGLJob *j = VKSP_PTR(p);
    glslang_program_t *program = VKSP_PTR(handle);
    *j->common.size = glslang_program_SPIRV_get_size(program) * sizeof(unsigned int);
    *j->common.bytes = (uint8_t *)glslang_program_SPIRV_get_ptr(program);
    *j->common.owner = program;
    return true;
}
