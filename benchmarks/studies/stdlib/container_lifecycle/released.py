"""Link the historical client against the compiler release's own standard library."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

from engine import digest, original_plan
from prepare import FROZEN, issuer, issuer_lock, programs, stage_input


def programs_for_release(repo, cache, role, compiler, kind, family, args, overrides):
    target = cache / "actors" / role / ("release-" + compiler) / kind
    with issuer_lock(target):
        if (target / "environment.json").is_file():
            return target
        held = programs(repo, cache, role, compiler, kind, args, overrides)
        core = issuer(repo, cache, compiler, args.lake, overrides)
        library = stage_input(repo, cache, compiler) / "core/std"
        old_library = (cache / "clients" / role / compiler / "core/std").resolve()
        original = held / (kind + "-source") / "workload.vive"
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            output = Path(temporary)
            unit = output / kind
            unit.mkdir(parents=True)
            source = output / "workload.vive"
            lines = []
            imports = []
            for line in original.read_text().splitlines():
                if line.startswith("import ") and line.endswith(".vive"):
                    relative = (original.parent / line.split(" ", 1)[1]).resolve().relative_to(old_library)
                    imports.append(str(relative))
                    line = "import " + os.path.relpath(library / relative, source.parent)
                lines.append(line)
            source.write_text("\n".join(lines) + "\n")
            symbol = "vive_" + kind
            c_file, obj = unit / (kind + ".c"), unit / (kind + ".o")
            c_file.write_bytes(subprocess.check_output(
                [core / ".lake/build/bin/nativeC", "export", source, kind, symbol]))
            subprocess.run([args.cc, "-O3", "-std=c11", "-march=x86-64-v3", "-I", core / "runtime",
                            "-DVIVE_OBSERVE=0", "-c", c_file, "-o", obj], check=True)
            driver = held / kind / (kind + "-vive-driver.o")
            audit = kind + "-vive-audit-driver.o"
            (unit / audit).symlink_to((held / kind / audit).resolve())
            checks = []
            for layout, objects in (("clock-first", [driver, obj]), ("kernel-first", [obj, driver])):
                exe = output / f"{kind}-vive-{layout}"
                subprocess.run([args.cc, "-Wl,-u," + symbol, *objects, "-pthread", "-lm", "-ldl",
                                "-o", exe], check=True)
                for case in original_plan(family)["cases"]:
                    current_kind, size, mode, selected_layout = case
                    if current_kind != kind or selected_layout != layout:
                        continue
                    value, _ = map(int, subprocess.check_output(
                        [exe, str(size), str(mode), "1"], text=True).split())
                    if value != digest(family)(kind, size, mode):
                        raise ValueError(f"{exe} failed the original result for {case}")
                    checks.append({"case": case, "checksum": value})
            (output / "environment.json").write_text(json.dumps({
                "compiler": FROZEN[compiler], "library": FROZEN[compiler], "imports": imports,
                "held_client": str(original), "original_output_checks": checks}, indent=2) + "\n")
            output.rename(target)
    return target
