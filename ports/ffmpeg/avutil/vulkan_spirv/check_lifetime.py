"""Compare GLSL SDK ownership and concurrent initialization on Linux."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.vulkan_check import compile_client

SHADERC = ("compiler_initialize", "compile_options_initialize", "compile_into_spv", "result_release")
GLSLANG = ("initialize_process", "finalize_process", "shader_create", "shader_delete",
           "program_create", "program_delete")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()
    for label, build in (("stock", args.stock), ("vive", args.vive)):
        shaderc = "#define CONFIG_LIBSHADERC 1" in (build / "config.h").read_text()
        sdk, functions = ("shaderc", SHADERC) if shaderc else ("glslang", GLSLANG)
        work = args.work.resolve() / sdk / label
        exe = compile_client(HERE / "lifetime.c", build.resolve(), work,
                             object_name="libavfilter/vulkan_" + sdk,
                             ldflags=["-Wl,--wrap=" + sdk + "_" + name for name in functions])
        result = subprocess.run([exe], capture_output=True)
        (work / "stdout").write_bytes(result.stdout)
        (work / "stderr").write_bytes(result.stderr)
        result.check_returncode()
        print(label, result.stdout.decode().strip(), sep="\n")
        if label == "vive" and any("SDK handles 0" not in line for line in result.stdout.decode().splitlines()
                                   if line.startswith("compile ")):
            raise SystemExit("the shader driver retained an SDK handle")


if __name__ == "__main__":
    main()
