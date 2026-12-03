"""Build from a Vive checkout with its pinned Lean toolchain."""
from pathlib import Path
import json
import os
import platform
import subprocess
import sys
import tempfile
import tomllib

from wheel.wheelfile import WheelFile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CORE = ROOT / "core"


def target():
    # A universal Python can run on either Mac architecture. The bundled
    # executable has only the architecture of the active Lean toolchain.
    arch = platform.machine()
    if sys.platform == "darwin" and arch == "arm64":
        return "macosx_15_0_arm64", ["-mmacosx-version-min=15.0"], ["-Wl,-dead_strip,-S,-x"]
    if sys.platform == "linux" and arch in ("x86_64", "aarch64"):
        link = ["-Wl,--gc-sections,--icf=safe,-s"]
        if arch == "aarch64":
            # glibc exports __stack_chk_guard from the dynamic loader here.
            # The host-compiled file reader needs it, but Lean's sysroot
            # omits the loader normally supplied by the libc linker script.
            link.append("-Wl,--as-needed,/lib/ld-linux-aarch64.so.1")
        return "linux_" + arch, [], link
    raise RuntimeError(f"unsupported Vive wheel host: {sys.platform}/{arch}")


def compiler(flags, link):
    sys.path.insert(0, str(ROOT))
    from benchmarks.build import lake_for
    lake = lake_for(CORE, None)
    lean = Path(subprocess.check_output([lake, "env", "lean", "--print-prefix"],
                                        cwd=CORE, text=True).strip())
    env = os.environ.copy()
    if sys.platform == "darwin":
        # Use Apple's linker for the file-reader dylib as well as the executable.
        # Lean 4.19's bundled linker emits an invalid __DATA_CONST segment.
        env.update(LEAN_CC="/usr/bin/clang", MACOSX_DEPLOYMENT_TARGET="15.0",
                   LIBRARY_PATH=os.pathsep.join(map(str, (lean / "lib/lean", lean / "lib"))))
    # Keep size-optimized objects separate from the ordinary developer build.
    # Lean 4.19 treats even Lean.Data.Json as use of the elaborator. Only
    # PythonMain's C startup needs the runtime form. All module initializers
    # still run, and no Lean interpreter or elaborator is invoked by this CLI.
    compile_flags = ['-Os', '-ffunction-sections', '-fdata-sections', *flags]
    config = ('buildDir = ".lake/wheel"\n'
              f'moreLeancArgs = {json.dumps(compile_flags)}\n'
              + (CORE / "lakefile.toml").read_text() +
              '\n[[lean_exe]]\nname = "compiler"\nroot = "PythonMain"\n'
              'moreLeancArgs = ["-Dlean_initialize=lean_initialize_runtime_module"]\n'
              f'moreLinkArgs = {json.dumps(flags + link)}\n')
    with tempfile.TemporaryDirectory() as tmp:
        recipe = Path(tmp) / "wheel.toml"
        recipe.write_text(config)
        subprocess.run([lake, "-f", recipe, "build", "compiler"], cwd=CORE, env=env, check=True)
    return CORE / ".lake/wheel/bin/compiler", lean


def build_wheel(wheel_directory, config_settings=None, metadata_directory=None):
    spec = tomllib.loads((HERE / "pyproject.toml").read_text())["project"]
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    version = tomllib.loads((CORE / "lakefile.toml").read_text())["version"] + "+g" + revision
    host, flags, link = target()
    binary, lean = compiler(flags, link)
    tag = "py3-none-" + host
    name = spec["name"].replace("-", "_")
    filename = f"{name}-{version}-{tag}.whl"
    info = f"{name}-{version}.dist-info"
    with WheelFile(os.path.join(wheel_directory, filename), "w") as w:
        for path in sorted((HERE / "vive").glob("*.py")):
            w.write(path, "vive/" + path.name)
        # The compiler resolves std/ three levels above the executable directory.
        w.write(binary, "vive/libexec/vive/bin/compiler")
        for pattern in ("runtime/*.[ch]", "std/*.vive", "std/native/*.vive", "std/vive.toml",
                        "tools/packages/*.py", "tools/native_build_inputs.py"):
            for path in sorted(CORE.glob(pattern)):
                w.write(path, "vive/" + str(path.relative_to(CORE)))
        for path in ("LICENSE", "NOTICE"):
            w.write(ROOT / path, f"{info}/licenses/{path}")
        for path in ("LICENSE", "LICENSES"):
            w.write(lean / path, f"{info}/licenses/lean/{path}")
        w.writestr(info + "/METADATA", f"Metadata-Version: 2.1\nName: {spec['name']}\n"
                   f"Version: {version}\nRequires-Python: {spec['requires-python']}\n"
                   f"Summary: {spec['description']}\n")
        w.writestr(info + "/WHEEL", f"Wheel-Version: 1.0\nGenerator: vive\nRoot-Is-Purelib: false\nTag: {tag}\n")
        scripts = "".join(f"{k} = {v}\n" for k, v in spec["scripts"].items())
        w.writestr(info + "/entry_points.txt", "[console_scripts]\n" + scripts)
    return filename
