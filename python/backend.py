"""Build from a Vive checkout with its pinned Lean toolchain."""
from pathlib import Path
import json
import os
import subprocess
import sys
import sysconfig
import tempfile
import tomllib

from wheel.wheelfile import WheelFile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CORE = ROOT / "core"


def compiler():
    sys.path.insert(0, str(ROOT))
    from benchmarks.build import lake_for
    lake = lake_for(CORE, None)
    lean = Path(subprocess.check_output([lake, "env", "lean", "--print-prefix"],
                                        cwd=CORE, text=True).strip())
    if sys.platform == "darwin":
        link = ["-Wl,-dead_strip,-S,-x"]
    elif sys.platform == "linux":
        link = ["-Wl,--gc-sections,--icf=safe,-s"]
    else:
        raise RuntimeError("Vive requires Linux or macOS")
    # Keep size-optimized objects separate from the ordinary developer build.
    # Lean 4.19 treats even Lean.Data.Json as use of the elaborator. Only
    # PythonMain's C startup needs the runtime form. All module initializers
    # still run, and no Lean interpreter or elaborator is invoked by this CLI.
    config = ('buildDir = ".lake/wheel"\n'
              'moreLeancArgs = ["-Os","-ffunction-sections","-fdata-sections"]\n'
              + (CORE / "lakefile.toml").read_text() +
              '\n[[lean_exe]]\nname = "compiler"\nroot = "PythonMain"\n'
              'moreLeancArgs = ["-Dlean_initialize=lean_initialize_runtime_module"]\n'
              f'moreLinkArgs = {json.dumps(link)}\n')
    with tempfile.TemporaryDirectory() as tmp:
        recipe = Path(tmp) / "wheel.toml"
        recipe.write_text(config)
        subprocess.run([lake, "-f", recipe, "build", "compiler"], cwd=CORE, check=True)
    return CORE / ".lake/wheel/bin/compiler", lean


def build_wheel(wheel_directory, config_settings=None, metadata_directory=None):
    spec = tomllib.loads((HERE / "pyproject.toml").read_text())["project"]
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    version = tomllib.loads((CORE / "lakefile.toml").read_text())["version"] + "+g" + revision
    binary, lean = compiler()
    platform = sysconfig.get_platform().replace("-", "_").replace(".", "_")
    tag = "py3-none-" + platform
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
