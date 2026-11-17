/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/vulkan_spirv.h"

static void record_log(void *ctx, int level, const char *fmt, va_list args)
{
    printf("log %d ", level);
    vprintf(fmt, args);
}

static const struct Shader {
    VkShaderStageFlagBits stage;
    const char *name, *source;
} shaders[] = {
    { VK_SHADER_STAGE_COMPUTE_BIT, "scan",
      "#version 460\nlayout(local_size_x=2) in;\n"
      "layout(binding=0) buffer Data { uint data[]; };\nvoid main() { data[gl_LocalInvocationID.x] += 17u; }\n" },
    { VK_SHADER_STAGE_VERTEX_BIT, "vertex", "#version 460\nvoid main() { gl_Position=vec4(0,0,0,1); }\n" },
    { VK_SHADER_STAGE_FRAGMENT_BIT, "fragment",
      "#version 460\nlayout(location=0) out vec4 color; void main() { color=vec4(0.5); }\n" },
    { VK_SHADER_STAGE_MISS_BIT_KHR, "raymiss",
      "#version 460\n#extension GL_EXT_ray_tracing : require\nlayout(location=0) rayPayloadInEXT vec3 payload;\n"
      "void main() { payload=vec3(0); }\n" },
    { VK_SHADER_STAGE_MESH_BIT_EXT, "mesh",
      "#version 460\n#extension GL_EXT_mesh_shader : require\nlayout(local_size_x=1) in;\n"
      "layout(triangles,max_vertices=3,max_primitives=1) out;\nvoid main() { SetMeshOutputsEXT(0,0); }\n" },
    { VK_SHADER_STAGE_COMPUTE_BIT, "preprocessor", "#version 460\n#error deliberate\n" },
    { VK_SHADER_STAGE_FRAGMENT_BIT, "parser", "#version 460\nvoid main() { missing symbol; }\n" },
    { VK_SHADER_STAGE_VERTEX_BIT, "linker", "#version 460\nvoid not_an_entry() {}\n" },
};
static int exercise(FFVkSPIRVCompiler *compiler, unsigned index, uint64_t ext)
{
    const struct Shader *source = &shaders[index];
    FFVulkanContext ctx = { .extensions = ext };
    FFVulkanShader sh = { .name = source->name, .stage = source->stage };
    uint8_t sentinel, *bytes = &sentinel;
    size_t size = 17;
    void *owner = &sentinel;
    av_bprint_init(&sh.src, 0, AV_BPRINT_SIZE_UNLIMITED);
    av_bprintf(&sh.src, "%s", source->source);
    int rc = compiler->compile_shader(&ctx, compiler, &sh, &bytes, &size, "main", &owner);
    printf("%s %u %d %zu\n", source->name, index, rc, size);
    if (rc == 0) {
        uint32_t magic;
        if (!owner || !bytes || size < sizeof(magic)) return 1;
        memcpy(&magic, bytes, sizeof(magic));
        if (magic != 0x07230203 || fwrite(bytes, 1, size, stdout) != size) return 2;
    } else if (owner || bytes != &sentinel || size != 17) {
        return 3;
    }
    compiler->free_shader(compiler, &owner);
    compiler->free_shader(compiler, &owner);
    compiler->free_shader(compiler, NULL);
    av_bprint_finalize(&sh.src, NULL);
    return owner != NULL;
}
int main(void)
{
    const uint64_t modes[] = { 0, FF_VK_EXT_DEBUG_UTILS, FF_VK_EXT_RELAXED_EXTENDED_INSTR,
                              FF_VK_EXT_DEBUG_UTILS | FF_VK_EXT_RELAXED_EXTENDED_INSTR };
    FFVkSPIRVCompiler *a = ff_vk_spirv_init(), *b = ff_vk_spirv_init();
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(record_log);
    if (!a || !b) return 10;
    for (unsigned m = 0; m < sizeof(modes) / sizeof(*modes); m++)
        for (unsigned i = 0; i < sizeof(shaders) / sizeof(*shaders); i++)
            if (exercise(m & 1 ? a : b, i, modes[m])) return 11;
    a->uninit(&a);
    if (a || exercise(b, 0, 0)) return 12;
    b->uninit(&b);
    a = ff_vk_spirv_init();
    if (!a || b || exercise(a, 1, 0)) return 13;
    a->uninit(&a);
    return a != NULL;
}
