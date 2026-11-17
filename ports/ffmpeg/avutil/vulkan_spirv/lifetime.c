/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Linux linker wrappers count the real SDK handles owned by FFmpeg. */
#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/vulkan_spirv.h"

static int fail, active;
static _Atomic int starts, stops;
static pthread_barrier_t barrier;
#if CONFIG_LIBSHADERC
#include <shaderc/shaderc.h>
extern __typeof__(shaderc_result_release) __wrap_shaderc_result_release;
extern __typeof__(shaderc_compile_into_spv) __wrap_shaderc_compile_into_spv;
extern __typeof__(shaderc_compile_options_initialize) __wrap_shaderc_compile_options_initialize;
extern __typeof__(shaderc_compiler_initialize) __wrap_shaderc_compiler_initialize;
static shaderc_compilation_result_t last;
extern shaderc_compiler_t __real_shaderc_compiler_initialize(void);
extern shaderc_compile_options_t __real_shaderc_compile_options_initialize(void);
extern shaderc_compilation_result_t __real_shaderc_compile_into_spv(shaderc_compiler_t, const char *, size_t,
            shaderc_shader_kind, const char *, const char *, shaderc_compile_options_t);
extern void __real_shaderc_result_release(shaderc_compilation_result_t);
shaderc_compiler_t __wrap_shaderc_compiler_initialize(void)
{
    starts++;
    return fail == 1 ? NULL : __real_shaderc_compiler_initialize();
}
shaderc_compile_options_t __wrap_shaderc_compile_options_initialize(void)
{
    return fail == 2 ? NULL : __real_shaderc_compile_options_initialize();
}
shaderc_compilation_result_t __wrap_shaderc_compile_into_spv(shaderc_compiler_t p, const char *src, size_t n,
             shaderc_shader_kind stage, const char *file, const char *entry, shaderc_compile_options_t opts)
{
    last = __real_shaderc_compile_into_spv(p, src, n, stage, file, entry, opts);
    active += !!last;
    return last;
}
void __wrap_shaderc_result_release(shaderc_compilation_result_t result)
{
    if (result) active--;
    stops++;
    __real_shaderc_result_release(result);
}
#else
#include <glslang/Include/glslang_c_interface.h>
extern __typeof__(glslang_program_delete) __wrap_glslang_program_delete;
extern __typeof__(glslang_program_create) __wrap_glslang_program_create;
extern __typeof__(glslang_shader_delete) __wrap_glslang_shader_delete;
extern __typeof__(glslang_shader_create) __wrap_glslang_shader_create;
extern __typeof__(glslang_finalize_process) __wrap_glslang_finalize_process;
extern __typeof__(glslang_initialize_process) __wrap_glslang_initialize_process;
extern int __real_glslang_initialize_process(void);
extern void __real_glslang_finalize_process(void);
extern glslang_shader_t *__real_glslang_shader_create(const glslang_input_t *);
extern void __real_glslang_shader_delete(glslang_shader_t *);
extern glslang_program_t *__real_glslang_program_create(void);
extern void __real_glslang_program_delete(glslang_program_t *);
int __wrap_glslang_initialize_process(void)
{
    starts++;
    return fail == 1 ? 0 : __real_glslang_initialize_process();
}
void __wrap_glslang_finalize_process(void) { stops++; __real_glslang_finalize_process(); }
glslang_shader_t *__wrap_glslang_shader_create(const glslang_input_t *input)
{
    glslang_shader_t *s = fail == 2 ? NULL : __real_glslang_shader_create(input);
    active += !!s;
    return s;
}
void __wrap_glslang_shader_delete(glslang_shader_t *shader)
{
    active -= !!shader;
    __real_glslang_shader_delete(shader);
}
glslang_program_t *__wrap_glslang_program_create(void)
{
    glslang_program_t *p = fail == 3 ? NULL : __real_glslang_program_create();
    active += !!p;
    return p;
}
void __wrap_glslang_program_delete(glslang_program_t *p)
{
    active -= !!p;
    __real_glslang_program_delete(p);
}
#endif
static int attempt(FFVkSPIRVCompiler *c, int error, int bad_source)
{
    FFVulkanContext s = { 0 };
    FFVulkanShader sh = { .name = "ownership", .stage = VK_SHADER_STAGE_COMPUTE_BIT };
    uint8_t value, *data = &value;
    size_t size = 17;
    void *owner = &value;
    av_bprint_init(&sh.src, 0, AV_BPRINT_SIZE_UNLIMITED);
    av_bprintf(&sh.src, "#version 460\n%s\n", bad_source ? "#error intentional" :
                                                    "layout(local_size_x=1) in; void main() {}");
    int actual = c->compile_shader(&s, c, &sh, &data, &size, "main", &owner);
    av_bprint_finalize(&sh.src, NULL);
    if (actual != error || (actual && (data != &value || size != 17 || owner))) return 1;
    c->free_shader(c, &owner);
    printf("compile %d, SDK handles %d\n", actual, active);
    return !!owner;
}
static void *cycle(void *unused)
{
    for (int i = 0; i < 3; i++) {
        FFVkSPIRVCompiler *c = ff_vk_spirv_init();
        if (!c) abort();
        pthread_barrier_wait(&barrier);
        c->uninit(&c);
        pthread_barrier_wait(&barrier);
    }
    return NULL;
}
int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    fail = 1;
    if (ff_vk_spirv_init()) return 1;
    fail = 0;
    FFVkSPIRVCompiler *a = ff_vk_spirv_init(), *b = ff_vk_spirv_init();
    if (!a || !b) return 2;
    a->uninit(&a);
    fail = 2;
    if (attempt(b, AVERROR(ENOMEM), 0) || active) return 3;
    fail = 0;
    if (attempt(b, 0, 0) || active) return 4;
    if (attempt(b, AVERROR(EINVAL), 1)) return 5;
#if CONFIG_LIBSHADERC
    /* Release the original driver's orphan after it has been observed. */
    if (active) { __real_shaderc_result_release(last); active--; }
#else
    if (active) return 6;
    fail = 3;
    if (attempt(b, AVERROR(EINVAL), 0) || active) return 7;
    if (starts != 2 || stops) return 8;
#endif
    b->uninit(&b);
    printf("opens %d, releases %d\n", starts, stops);
    if (b || active) return 9;
    pthread_t threads[6];
    int before = starts;
    fail = 0;
    if (pthread_barrier_init(&barrier, NULL, 6)) return 10;
    for (unsigned i = 0; i < 6; i++)
        if (pthread_create(&threads[i], NULL, cycle, NULL)) abort();
    for (unsigned i = 0; i < 6; i++)
        pthread_join(threads[i], NULL);
    pthread_barrier_destroy(&barrier);
    printf("concurrent initializations %d\n", starts - before);
    return starts - before != (CONFIG_LIBSHADERC ? 18 : 3);
}
