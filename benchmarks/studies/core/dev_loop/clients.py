"""Run the checked Clang clients at the end of a real compiler edit."""
from pathlib import Path
import re
import shutil
import subprocess
import sys


def command(argv, *, cwd=None, expected=0):
    result = subprocess.run(argv, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if result.returncode != expected:
        raise RuntimeError(f"{argv}: {result.stderr.decode(errors='replace')}")
    return result.stdout


def png(root, out, cc, withdrawn):
    port = root / "ports/ffmpeg"
    sys.path.insert(0, str(port))
    import png_encode_check as fixture

    native = root / "core/.lake/build/bin/nativeC"
    names = ["png_encode_" + name for name in ("plan", "prefix", "pass", "row", "chunk")]
    units = out / "units"
    units.mkdir()
    exports = [item for name in names for item in (name, "vive_" + name)]
    command([native, "export-many", port / "png_encode.vive", units, *exports])
    header = out / "alloc.h"
    header.write_text("#include <stdlib.h>\nvoid *png_test_alloc(size_t);\nvoid png_test_free(void *);\n"
                      "#define VV_MALLOC png_test_alloc\n#define VV_FREE png_test_free\n")
    flags = [cc, "-std=c11", "-O2", "-I", root / "core/runtime", "-I", port]
    adapter = out / "png_output.o"
    command([*flags, "-include", header, "-c", port / "png_output.c", "-o", adapter])
    sources = [units / ("vive_" + name + ".c") for name in names]
    exe = out / "png-encode"
    command([*flags, *sources, adapter, port / "png_encode_driver.c", "-lz", "-o", exe])
    results = []
    for fmt, w, h, seed in (("rgba", 17, 11, 73), ("gray16be", 9, 7, 11)):
        color, depth = fixture.FORMATS[fmt]
        grid = fixture.planes(w, h, color, depth, seed)
        raw = out / (fmt + ".raw")
        raw.write_bytes(fixture.raw_frame(grid, fmt))
        for interlace in (0, 1):
            for mode in (0, 4, 5):
                data = command([exe, raw, fmt, str(w), str(h), str(mode), str(interlace)])
                chunks, scanlines = fixture.read_png(data)
                if scanlines != fixture.expected_scanlines(grid, color, depth, interlace, mode):
                    raise ValueError(f"wrong PNG scanlines for {fmt}, {interlace=}, {mode=}")
                image = out / f"{fmt}-{interlace}-{mode}.png"
                image.write_bytes(data)
                results.append(dict(format=fmt, interlace=interlace, filter=mode,
                                    bytes=len(data), scanline_bytes=len(scanlines),
                                    chunks=[part.decode() for part, _ in chunks]))
    short = out / "short.raw"
    short.write_bytes(bytes(3))
    if command([exe, short, "rgba", "1", "1", "4", "0"], expected=1):
        raise ValueError("short input produced PNG data")
    return dict(exports=names, images=results, short_frame_refused=True)


def record_fields(root, out, cc, withdrawn):
    fixture = root / "core/bench/owned-collections/result_fields.py"
    text = fixture.read_text()
    if withdrawn:
        # With the real forwarding edit removed, these two successful producers
        # stage their field. The three pre-existing staged cases keep their oracles.
        text = text.replace('(("produce", True), ("produce_recursive", True),',
                            '(("produce", False), ("produce_recursive", False),')
    namespace = {"__file__": str(fixture)}
    exec(compile(text, str(fixture), "exec"), namespace)
    stable = root / "client-fields"
    stable.mkdir(exist_ok=True)
    cases = {}
    current = None

    def invoke(*argv):
        nonlocal current
        if len(argv) > 1 and argv[1] == "export":
            probe = (stable / "result-probe.vive").read_text()
            name = re.search(r"^  call (\w+) source mode packet else refused$", probe, re.M)[1]
            current = out / name
            current.mkdir()
            (current / "result-probe.vive").write_text(probe)
            cases[name] = dict(forwarded=name in ("produce", "produce_recursive") and not withdrawn)
            value = command(argv)
            (current / "result-unit.c").write_bytes(value)
            return value.decode()
        if argv[0] == cc:
            shutil.copyfile(stable / "result-driver.c", current / "result-driver.c")
            result = command(argv)
            shutil.copyfile(stable / "result-driver", current / "result-driver")
            return result.decode()
        return command(argv).decode()

    namespace["check_results"](root / "core/.lake/build/bin/nativeC", cc,
                               ["-std=c11", "-O2", "-I", root / "core/runtime"], stable, invoke)
    return dict(programs=cases)


def remaining(root, out, cc, withdrawn):
    checker = root / "core/bench/optimizer/remaining-bounds/check.py"
    result = command([sys.executable, checker, "--core", root / "core", "--work", out / "checked",
                      "--cc", cc, "--png", root / "ports/ffmpeg/png_encode.vive"])
    return dict(checked=result.decode().splitlines())


def owned_vector(root, out, cc, withdrawn):
    core = root / "core"
    owner = core / "bench/owned-vector"
    units = []
    for label in ("entry", "pair", "pair_drop", "empty", "mixed"):
        unit = out / (label + ".c")
        unit.write_bytes(command([core / ".lake/build/bin/nativeC", "export", owner / "ownership.vive",
                                  "probe_" + label, "vive_" + label]))
        units.append(unit)
    allocator = out / "allocators.h"
    allocator.write_text("#include <stddef.h>\nvoid *audit_calloc(size_t, size_t);\n"
                         "void *audit_realloc(void *, size_t);\nvoid audit_free(void *);\n"
                         "#define VV_CALLOC audit_calloc\n#define VV_REALLOC audit_realloc\n#define VV_FREE audit_free\n")
    exe = out / "owned"
    command([cc, "-std=c11", "-O2", "-I", core / "runtime", "-include", allocator,
             *units, owner / "ownership_driver.c", "-o", exe])
    return dict(exports=[unit.stem for unit in units], host=command([exe]).decode().splitlines())


CLIENTS = {"png": png, "record-fields": record_fields, "remaining": remaining,
           "remaining-import": remaining, "record-declarations": owned_vector, "slice-instruction": owned_vector}
