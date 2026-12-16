"""Check the build dependencies and warm export of embedded Vive sources."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[2]


def includes(core):
    modules = sorted([*core.glob("*.lean"), *(core / "Vive").rglob("*.lean")])
    for module in modules:
        name = ".".join(module.relative_to(core).with_suffix("").parts)
        for path in re.findall(r'\binclude_str\s+"([^"]+\.vive)"', module.read_text()):
            yield name, module.parent / path


def build(core, target, *, check_fresh=False, capture=False):
    options = ["--no-build"] if check_fresh else []
    return subprocess.run(["lake", *options, "build", f"+{target}:olean"],
                          cwd=core, capture_output=capture, text=True)


def export(core, fixture="spec/examples/utf8-octet-search.vive", entry="main"):
    return subprocess.check_output(["lake", "env", "lean", "--run", "NativeMain.lean", "export",
                                    CORE / fixture, entry, "vive_lookup"],
                                   cwd=core, env={**os.environ, "VIVE_LIBRARY_ROOT": str(CORE.parent)})


def main():
    with tempfile.TemporaryDirectory() as tmp:
        core = Path(tmp)
        for name in ("Vive", "std", "runtime/source_io"):
            shutil.copytree(CORE / name, core / name, ignore=shutil.ignore_patterns(".lake"))
        for source in [*CORE.glob("*.lean"), CORE / "lakefile.toml", CORE / "lean-toolchain", CORE / "lake-manifest.json"]:
            shutil.copyfile(source, core / source.name)

        build(core, "NativeMain").check_returncode()
        baseline = export(core)
        export(core, "bench/optimizer/finite-fma/accumulate.vive", "repeat_rows")
        for module, source in includes(core):
            build(core, module, check_fresh=True).check_returncode()
            original = source.read_bytes()
            source.write_bytes(original + b"\n# build dependency probe\n")
            if build(core, module, check_fresh=True).returncode == 0:
                raise AssertionError(f"{module} stayed fresh after editing {source.name}")
            build(core, "Vive.Core.Result", check_fresh=True).check_returncode()
            source.write_bytes(original)
            build(core, module).check_returncode()

        # Scan kernels check their bundled helpers during Lean elaboration.
        helper = core / "std/word_byte_lanes.vive"
        original = helper.read_bytes()
        helper.write_bytes(original + b"\ninvalid_embedded_lane_source\n")
        build(core, "Vive.Core.Keys.Generation", check_fresh=True).check_returncode()
        rejected = build(core, "NativeMain", capture=True)
        diagnostic = rejected.stdout + rejected.stderr
        if rejected.returncode == 0 or helper.name not in diagnostic:
            raise AssertionError(f"Warm build missed the invalid embedded helper.\n{diagnostic}")
        helper.write_bytes(original)
        build(core, "NativeMain").check_returncode()
        if export(core) != baseline:
            raise AssertionError("Restoring the embedded helper changed the warm export.")


if __name__ == "__main__":
    main()
