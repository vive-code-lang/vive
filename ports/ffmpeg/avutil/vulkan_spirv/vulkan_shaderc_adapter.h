/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vulkan_spirv_job.h"
#include <vksp_shaderc_catalog.h>
static const int vksc_levels[] = { AV_LOG_DEBUG, AV_LOG_WARNING, AV_LOG_ERROR };

static int shdc_shader_compile(VKSP_COMPILE_PARAMETERS)
{
    VkSPJob job = { s, compiler, shader, data, size, entry, owner };
    VKSP_COMPILE(vive_vksc_compile, &job);
}
static void shdc_shader_free(FFVkSPIRVCompiler *ctx, void **slot)
{
    av_assert0(vive_vksc_free(VKSP_WORD(slot)));
}
static void shdc_uninit(FFVkSPIRVCompiler **slot)
{
    av_assert0(vive_vksc_close(VKSP_WORD(slot)));
}
FFVkSPIRVCompiler *ff_vk_shaderc_init(void)
{
    uint64_t compiler;
    av_assert0(vive_vksc_open(&compiler));
    return VKSP_PTR(compiler);
}

bool ff_vksc_shell(uint64_t *out)
{
    FFVkSPIRVCompiler *p = av_mallocz(sizeof(*p));
    if (p)
        *p = (FFVkSPIRVCompiler){ .compile_shader = shdc_shader_compile, .free_shader = shdc_shader_free,
                                  .uninit = shdc_uninit };
    *out = VKSP_WORD(p);
    return true;
}

bool ff_vksc_drop(uint64_t p)
{
    av_free(VKSP_PTR(p));
    return true;
}

bool ff_vksc_initialize(uint64_t p, uint64_t *ok)
{
    FFVkSPIRVCompiler *c = VKSP_PTR(p);
    c->priv = shaderc_compiler_initialize();
    *ok = c->priv != NULL;
    return true;
}

bool ff_vksc_shutdown(uint64_t p)
{
    FFVkSPIRVCompiler *c = VKSP_PTR(p);
    shaderc_compiler_release(c->priv);
    return true;
}

bool ff_vksc_options(uint64_t *out)
{
    *out = VKSP_WORD(shaderc_compile_options_initialize());
    return true;
}

bool ff_vksc_configure(uint64_t p, uint64_t symbols, uint64_t unoptimized)
{
    shaderc_compile_options_t o = VKSP_PTR(p);
    shaderc_compile_options_set_target_env(o, shaderc_target_env_vulkan, shaderc_env_version_vulkan_1_3);
    shaderc_compile_options_set_target_spirv(o, shaderc_spirv_version_1_6);
    if (symbols)
        shaderc_compile_options_set_generate_debug_info(o);
    shaderc_compile_options_set_optimization_level(o, unoptimized ? shaderc_optimization_level_zero :
                                                                 shaderc_optimization_level_performance);
    return true;
}

bool ff_vksc_translate(uint64_t p, uint64_t options, uint64_t row, uint64_t *result)
{
    VkSPJob *j = VKSP_PTR(p);
    const char *src = j->shader->src.str;
    *result = VKSP_WORD(shaderc_compile_into_spv(j->compiler->priv, src, strlen(src), vksp_shaderc_stages[row],
                                                j->shader->name, j->entry, VKSP_PTR(options)));
    return true;
}

bool ff_vksc_free_options(uint64_t p)
{
    shaderc_compile_options_release(VKSP_PTR(p));
    return true;
}

bool ff_vksc_diagnostics(uint64_t p, uint64_t *code, uint64_t *errors, uint64_t *warnings, uint64_t *message)
{
    shaderc_compilation_result_t r = VKSP_PTR(p);
    *code = shaderc_result_get_compilation_status(r);
    *errors = shaderc_result_get_num_errors(r);
    *warnings = shaderc_result_get_num_warnings(r);
    *message = VKSP_WORD(shaderc_result_get_error_message(r));
    return true;
}

bool ff_vksc_listing(uint64_t p, uint64_t level)
{
    VkSPJob *j = VKSP_PTR(p);
    ff_vk_shader_print(j->context, j->shader, vksc_levels[level]);
    return true;
}

bool ff_vksc_message(uint64_t p, uint64_t level, uint64_t text)
{
    VkSPJob *j = VKSP_PTR(p);
    av_log(j->context, vksc_levels[level], "%s\n", (const char *)VKSP_PTR(text));
    return true;
}

bool ff_vksc_status(uint64_t p, uint64_t level, uint64_t code, uint64_t errors, uint64_t warnings)
{
    VkSPJob *j = VKSP_PTR(p);
    av_log(j->context, vksc_levels[level], "shaderc compile status '%s' (%d errors, %d warnings)\n",
           vksp_statuses[code], (int)errors, (int)warnings);
    return true;
}

bool ff_vksc_publish(uint64_t p, uint64_t result)
{
    VkSPJob *j = VKSP_PTR(p);
    shaderc_compilation_result_t r = VKSP_PTR(result);
    *j->bytes = (uint8_t *)shaderc_result_get_bytes(r);
    *j->size = shaderc_result_get_length(r);
    *j->owner = r;
    return true;
}

bool ff_vksc_release(uint64_t p)
{
    shaderc_result_release(VKSP_PTR(p));
    return true;
}
