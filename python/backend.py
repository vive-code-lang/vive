"""Build from a Vive checkout with its pinned Lean toolchain."""
from pathlib import Path
import json
import os
import platform
import re
import subprocess
import sys
import tempfile
import tomllib
import uuid
import zipfile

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
        return "linux_" + arch, [], ["-Wl,--gc-sections,--icf=safe,-s", "-T", str(HERE / "compiler.ld")]
    raise RuntimeError(f"unsupported Vive wheel host: {sys.platform}/{arch}")


def compiler(flags, link, dev):
    sys.path.insert(0, str(ROOT))
    from scripts.lean_tools import lake_for
    lake = lake_for(CORE, None)
    lean = Path(subprocess.check_output([lake, "env", "lean", "--print-prefix"],
                                        cwd=CORE, text=True).strip())
    env = os.environ.copy()
    if platform.machine() in ("arm64", "aarch64"):
        # Use the same OS libraries for the native file reader and the final
        # link. Lean 4.19's glibc sysroot omits the ARM stack guard, and its
        # Mach-O linker produces a dylib that recent Apple loaders reject.
        env["LEAN_CC"] = "/usr/bin/clang"
        env["LIBRARY_PATH"] = os.pathsep.join(map(str, (lean / "lib/lean", lean / "lib")))
        if sys.platform == "darwin":
            env["MACOSX_DEPLOYMENT_TARGET"] = "15.0"
        else:
            # Prefer Lean's static GMP, libuv and C++ libraries to optional
            # system packages. libc and the loader come from the host together.
            link = [f"-L{lean / 'lib'}", f"-fuse-ld={lean / 'bin/ld.lld'}", *link]
    # Local wheels link the same objects as the checkout's tools. Hosted
    # wheels keep their size-optimized objects in a separate Lake build.
    build = ".lake/build" if dev else ".lake/wheel"
    compile_flags = [] if dev else ["-Os", "-ffunction-sections", "-fdata-sections", *flags]
    # Lean 4.19 treats even Lean.Data.Json as use of the elaborator. Only
    # PythonMain's C startup needs the runtime form. All module initializers
    # still run, and no Lean interpreter or elaborator is invoked by this CLI.
    config = (f'buildDir = "{build}"\n'
              f'moreLeancArgs = {json.dumps(compile_flags)}\n'
              + (CORE / "lakefile.toml").read_text() +
              '\n[[lean_exe]]\nname = "compiler"\nroot = "PythonMain"\n'
              'moreLeancArgs = ["-Dlean_initialize=lean_initialize_runtime_module"]\n'
              f'moreLinkArgs = {json.dumps(flags + link)}\n')
    with tempfile.TemporaryDirectory() as tmp:
        recipe = Path(tmp) / "wheel.toml"
        recipe.write_text(config)
        subprocess.run([lake, "-f", recipe, "build", "compiler"], cwd=CORE, env=env, check=True)
    return CORE / build / "bin/compiler", lean


def wheel_version(base, revision, dev):
    # Keep local builds below every hosted draft, even at the same commit.
    if dev:
        return f"{base}.dev0+g{revision}.wip{uuid.uuid4().hex}"
    edition = json.loads((ROOT / "docs/spec/compatibility.json").read_text())["edition"]
    draft = re.fullmatch(r"[0-9]+\.[0-9]+-draft\.([1-9][0-9]*)", edition)
    if not draft:
        raise ValueError(f"expected a draft edition for a preview wheel, found {edition!r}")
    return f"{base}.dev{draft[1]}+g{revision}"


def build_wheel(wheel_directory, config_settings=None, metadata_directory=None):
    spec = tomllib.loads((HERE / "pyproject.toml").read_text())["project"]
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    base = tomllib.loads((CORE / "lakefile.toml").read_text())["version"]
    dev = (config_settings or {}).get("dev") == "true"
    version = wheel_version(base, revision, dev)
    host, flags, link = target()
    binary, lean = compiler(flags, link, dev)
    tag = "py3-none-" + host
    name = spec["name"].replace("-", "_")
    filename = f"{name}-{version}-{tag}.whl"
    info = f"{name}-{version}.dist-info"
    compression = zipfile.ZIP_STORED if dev else zipfile.ZIP_DEFLATED
    with WheelFile(os.path.join(wheel_directory, filename), "w", compression=compression) as w:
        for path in sorted((HERE / "vive").glob("*.py")):
            w.write(path, "vive/" + path.name)
        # The compiler resolves std/ three levels above the executable directory.
        w.write(HERE / "vive/Vive.cmake", "vive/Vive.cmake")
        w.write(binary, "vive/libexec/vive/bin/compiler")
        w.writestr("vive/revision", revision + "\n")
        w.writestr("vive/compiler-release", base + "\n")
        w.writestr("vive/version", version + "\n")
        w.writestr("vive/surface/__init__.py", "")
        for module in ("authored_source", "context", "core_api", "core_declarations", "core_interface",
                       "driver_host", "edit", "edit_command", "export_groups", "json_wire", "native_driver",
                       "native_frontend", "native_library", "native_library_group", "native_link_layout",
                       "provider_snapshot", "resource_edit", "source_file"):
            path = f"surface/tools/{module}.py"
            w.write(ROOT / path, "vive/" + path)
        for pattern in ("runtime/*.[ch]", "std/*.vive", "std/native/*.vive", "std/vive.toml",
                        "packages/*/vive.toml", "packages/*/**/*.vive", "packages/*/**/*.h",
                        "tools/__init__.py", "tools/packages/*.py", "tools/native_build_inputs.py",
                        "tools/native_objects.py"):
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
