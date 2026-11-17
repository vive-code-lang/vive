"""Build the shaderc and glslang workers independently of either SDK."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from upstream.registration import c_string, checked_tables

HERE = Path(__file__).resolve().parent
SHADERC = tuple("vksc_" + name for name in ("compile", "open", "free", "close"))
GLSLANG = tuple("vkgl_" + name for name in ("compile", "open", "free", "close"))


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_vulkan_spirv.h"
    for name in (header, 'vulkan_spirv_job.h', 'vulkan_shaderc_adapter.h', 'vulkan_glslang_adapter.h'):
        copyfile(HERE / name, link / name)
    data = {key: bytes(values).split(b"\0")[:-1]
            for key, _, values in checked_tables(native, HERE / "catalog.vive")}
    sc = ["static const shaderc_shader_kind vksp_shaderc_stages[14] = {"]
    gl = ["static const glslang_stage_t vksp_glslang_stages[14] = {"]
    for row in data["vksp_stages"]:
        stage, shaderc, glslang, major = row.decode().split()
        sc.append(f"    [{stage}] = shaderc_{shaderc},")
        if major != "0":
            gl.append(f"#if GLSLANG_VERSION_MAJOR >= {major}")
        gl.append(f"    [{stage}] = GLSLANG_STAGE_{glslang},")
        if major != "0":
            gl.append("#endif")
    sc.extend(["};", "static const char *const vksp_statuses[] = {",
               *("    " + c_string(s) + "," for s in data["vksc_statuses"]), "};"])
    gl.extend(["};", "static const glslang_resource_t vksp_limits = {"])
    for row in data["vksp_limits"]:
        field, value = row.decode().split()
        gl.append(f"    .{field} = {value},")
    (link / "vksp_shaderc_catalog.h").write_text("\n".join([*sc, ""]))
    (link / "vksp_glslang_catalog.h").write_text("\n".join([*gl, "};", ""]))
    sources = (("shaderc.vive", SHADERC), ("glslang.vive", GLSLANG), ("policy.vive", ("vksp_stage",)))
    return archive_exports(link, native, runtime, cc, header, "libvive_vulkan_spirv.a",
                           ((HERE / name, roots, tuple(dict.fromkeys((HERE / name, HERE / "policy.vive")))) for name, roots in sources))
