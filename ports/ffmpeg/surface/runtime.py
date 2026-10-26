"""Build and check a runtime Surface Paeth leaf inside FFmpeg's registered PNG/APNG decoder."""
import argparse
from collections import Counter
import ctypes
import io
import json
import os
from pathlib import Path
import platform
import struct
import subprocess
import sys
import tarfile
import tempfile
import traceback
import zlib

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
UP = PORT / "upstream"
sys.path[:0] = [str(UP), str(PORT)]
from png_build import ENTRIES, build
from png_check import SIGNATURE, chunk, decode, direct, images, predict
from png_upstream_check import cross_fate, verify_build
from qoi_upstream_check import link_line
from reference import RELEASE, REVISION

ROOT = PORT.parents[1]
FROZEN_PORT = "14940d73a274d4cba5fc4da08f66842849ac4af7"
PUBLISHED_FRONTEND = "1301137954ef2a9fccb76c75dc51333ac42e6ffe"
OUT = ROOT / ".research-cache/ffmpeg/surface-paeth-runtime"
PATCH_PATHS = {"a/surface/compiler/frontend.py", "a/surface/compiler/cli.py"}


def run(*args, **kwargs):
    return subprocess.check_output(args, **kwargs)


def retain_result(directory, label, result, *, cwd=None, stdout=False):
    directory.mkdir(parents=True, exist_ok=True)
    (directory / (label + ".stderr")).write_bytes(result.stderr)
    if stdout:
        (directory / (label + ".stdout")).write_bytes(result.stdout)
    metadata = dict(argv=list(map(str, result.args)), cwd=str(cwd or Path.cwd()),
                    returncode=result.returncode, stdout_bytes=len(result.stdout))
    (directory / (label + ".json")).write_text(json.dumps(metadata, indent=2) + "\n")


def retain_sources(compose, evidence):
    source = evidence / "source"; source.mkdir()
    for name in ("paeth.vive", "surface-paeth.vive", "surface-rows.vive", "core-rows.vive", "paeth.map.json"):
        (source / name).write_bytes((compose / name).read_bytes())
    for path in (HERE / "runtime_map.lean", HERE / "runtime_trace.c", UP / "png_probe.c"):
        (source / path.name).write_bytes(path.read_bytes())


def git(*args):
    return run("git", "-C", ROOT, *args)


def prepare(args):
    out, core = args.out, args.core
    frontend, compose = out / "frontend", out / "compose"
    frontend.mkdir(parents=True, exist_ok=True)
    compose.mkdir(exist_ok=True)
    with tarfile.open(fileobj=io.BytesIO(git("archive", args.surface_revision, "surface"))) as archive:
        archive.extractall(frontend, filter="data")
    applied = []
    if args.compiler_patch:
        chunks = args.compiler_patch.read_text().split("--- ")
        parts = [c for c in chunks if c.splitlines() and c.splitlines()[0] in PATCH_PATHS]
        applied = sorted(c.splitlines()[0][2:] for c in parts)
        assert len(parts) == len(PATCH_PATHS)
        run("patch", "-p1", "--batch", cwd=frontend, input="".join("--- " + c for c in parts).encode())
    (compose / "paeth.vive").write_bytes(git("show", FROZEN_PORT + ":ports/ffmpeg/surface/paeth.vive"))
    run(sys.executable, frontend / "surface/vive", "emit-core-export", compose / "paeth.vive",
        "--entry", "paeth", "--output", compose / "surface-paeth.vive", "--map", compose / "paeth.map.json")
    rows = git("show", FROZEN_PORT + ":ports/ffmpeg/png.vive").decode()
    (compose / "core-rows.vive").write_text(rows)
    start = rows.index("# Paeth distances")
    end = rows.index("private proc png_pixel", start)
    connected = (rows[:start] + rows[end:]).replace("import storage\n", "import storage\nimport surface-paeth.vive\n")
    connected = connected.replace("call png_paeth left above corner prediction",
                                  "call surface_export left above corner prediction")
    (compose / "surface-rows.vive").write_text(connected)
    native = core / ".lake/build/bin/nativeC"
    for label, mode, filename in (("stock","stock","core-rows.vive"), ("core","vive","core-rows.vive"),
                                  ("surface","vive","surface-rows.vive")):
        build(out / label, args.archive, mode, native, args.cc, args.jobs, source=compose / filename)
    metadata = dict(surface_base=git("rev-parse", args.surface_revision).decode().strip(),
                    compiler_patch_files=applied, core_revision=args.core_revision, port_source=FROZEN_PORT)
    (out / "inputs.json").write_text(json.dumps(metadata, indent=2) + "\n")


def emit(native, source, name, symbol, unit):
    unit.write_bytes(run(native, "export", source, name, symbol))


def link_client(builddir, exe, objects, replace_png=False):
    cmd = link_line(builddir)
    if replace_png:
        i = cmd.index("-lvive_png")
        cmd[i:i+1] = objects
    else:
        cmd = [a for a in cmd if not (a.startswith("fftools/") and a.endswith(".o"))]
        i = cmd.index("ffmpeg_g") + 1
        cmd[i:i] = objects
    cmd[cmd.index("ffmpeg_g")] = exe
    run(*cmd, cwd=builddir)


def scalar(args, compose, stock, temp):
    native, inc = args.core / ".lake/build/bin/nativeC", args.core / "runtime"
    inputs = [(compose / "surface-paeth.vive", "surface_export", "vive_surface_paeth"),
              (HERE / "runtime_core.vive", "paeth", "vive_core_paeth")]
    objects = []
    for source, entry, symbol in inputs:
        c, o = temp / (symbol + ".c"), temp / (symbol + ".o")
        emit(native, source, entry, symbol, c)
        run(args.cc, "-std=c11", "-O3", "-I", inc, "-c", c, "-o", o)
        objects.append(o)
    obj = temp / "exhaustive.o"
    run(args.cc, "-std=c11", "-O3", "-I", stock, "-I", stock / "src", "-c",
        HERE / "runtime_check.c", "-o", obj)
    exe = temp / "exhaustive"
    link_client(stock, exe, [obj, *objects])
    result = json.loads(run(exe))
    assert result == {"stock_ffmpeg_core_surface_triples": 1 << 24, "refused_per_entry": 21}
    reference = [(0,0,0), (255,255,255), (0,3,1), (3,0,1), (0,255,128),
                 (256,0,0), (0,256,0), (0,0,2**64-1)]
    for source, entry, _ in inputs:
        for triple in reference:
            value = predict(4, *triple) if max(triple) <= 255 else None
            expected = {"status":"ok" if value is not None else "err", "result":value}
            assert json.loads(run(native,"reference",source,entry,*map(str,triple))) == expected
    result["reference_cases_per_entry"] = len(reference)
    return result


def tokens(surface):
    import tiktoken
    result = {}
    for label, source in (("surface", surface), ("direct_core", HERE / "runtime_core.vive")):
        data = source.read_bytes()
        result[label] = {"bytes":len(data)}
        for tokenizer in ("o200k_base", "cl100k_base"):
            result[label][tokenizer] = len(tiktoken.get_encoding(tokenizer).encode(data.decode()))
    return result


def row_abi(builddir, temp, cc):
    shared = temp / "rows.so"
    objs = [builddir.parent / "link" / (n + ".o") for n in ENTRIES]
    run(cc, "-shared", *objs, "-o", shared)
    lib = ctypes.CDLL(str(shared))
    span = [ctypes.c_void_p, ctypes.c_size_t]
    for name, count in zip(ENTRIES, (3,2)):
        fn = getattr(lib, "vive_" + name)
        fn.argtypes = span * count + [ctypes.c_uint64, ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint64)]
        fn.restype = ctypes.c_bool
    return direct(lib)


def traced(args, builddir, compose, temp, evidence):
    objects, symbols = [], {}
    for name, route, renamed in zip(ENTRIES, ("row","adam7"), ("png_real_row","png_real_inplace")):
        # Query the exact Core lowering for this export. Imported procedures can
        # get fresh names; the source origin identifies the generated Surface module.
        leaf = compose / "surface-paeth.vive"
        mapping = subprocess.run([str(a) for a in (args.lake, "env", "lean", "--run",
                                 HERE / "runtime_map.lean", compose / "surface-rows.vive", name, leaf)],
                                 cwd=args.core, capture_output=True)
        retain_result(evidence / "mapping", name, mapping, cwd=args.core, stdout=True)
        mapping.check_returncode()
        symbol, origin = mapping.stdout.decode().splitlines()
        assert Path(origin) == leaf
        symbols[route] = symbol
        c, o = temp / ("trace-" + name + ".c"), temp / ("trace-" + name + ".o")
        code = (builddir.parent / "link" / (name + ".c")).read_text()
        c.write_text(code + f'\n__attribute__((no_instrument_function)) const void *surface_leaf_{route}(void)'
                     + f' {{ return (const void *){symbol}; }}\n')
        (evidence / "trace-source" / c.name).write_bytes(c.read_bytes())
        run(args.cc, "-std=c11", "-O1", "-fno-inline", "-finstrument-functions", "-I", args.core / "runtime",
            "-Dvive_" + name + "=" + renamed, "-c", c, "-o", o)
        objects.append(o)
    for unit in (UP / "png_probe.c", HERE / "runtime_trace.c"):
        o = temp / (unit.stem + ".o")
        run(args.cc, "-std=c11", "-O2", "-I", UP, "-c", unit, "-o", o)
        objects.append(o)
    exe = temp / "ffmpeg-traced"
    link_client(builddir, exe, objects, replace_png=True)
    return exe, symbols


def trace_images(exe, fixtures, directory, evidence):
    by_class, scanline_kinds = {}, Counter()
    for fixture in fixtures:
        label = fixture["case"]
        animation = label.startswith("apng-")
        suffix = ".apng" if animation else ".png"
        fmt = fixture.get("pix_fmt", "rgba" if animation or "trns-" in label else "rgba64be")
        got = decode(exe, directory / (label + suffix), fmt, animation, probe_stream=False,
                     env={**os.environ, "VIVE_PNG_TRACE":"1"})
        retain_result(evidence / "trace-images", label, got)
        assert got.returncode == 0 and len(got.stdout) == fixture["pixel_bytes"]
        lines = got.stderr.decode().splitlines()
        rows = [line.split()[1:] for line in lines if line.startswith("VIVE-PNG-ROW ")]
        assert len(rows) == fixture["scanlines"]
        counts, routes = Counter(), set()
        for route, kind, bpp, size, prior in rows:
            routes.add(route)
            scanline_kinds[route,int(kind)] += 1
            if int(kind) == 4:
                counts[route] += int(size)
        actual, = [line.split()[1:] for line in lines if line.startswith("VIVE-SURFACE-COUNTS ")]
        assert list(map(int, actual)) == [counts["row"], counts["adam7"]], (label, actual, counts)
        route, = routes
        category = ("APNG" if animation else "PNG") + "/" + route
        summary = by_class.setdefault(category, dict(files=0, registered_rows=0, paeth_leaf_calls=0))
        summary["files"] += 1
        summary["registered_rows"] += len(rows)
        summary["paeth_leaf_calls"] += counts[route]
    assert len(by_class) == 4 and all(c["paeth_leaf_calls"] > 0 for c in by_class.values())
    assert all(scanline_kinds[r,k] for r in ("row","adam7") for k in range(5))
    return by_class


def refused_leaf(args, surface, compose, temp, imagesdir, evidence):
    d = temp / "refusal"; d.mkdir()
    (d / "surface-rows.vive").write_bytes((compose / "surface-rows.vive").read_bytes())
    (d / "surface-paeth.vive").write_text(
        "import storage\nproc surface_export in a:word b:word c:word out?:word ok = out err =\n  return err\nend\n")
    retained = evidence / "refusal-source"
    retained.mkdir()
    for name in ("surface-rows.vive", "surface-paeth.vive"):
        (retained / name).write_bytes((d / name).read_bytes())
    obj = []
    for name in ENTRIES:
        c, o = d / (name + ".c"), d / (name + ".o")
        emit(args.core / ".lake/build/bin/nativeC", d / "surface-rows.vive", name, "vive_" + name, c)
        (retained / c.name).write_bytes(c.read_bytes())
        run(args.cc, "-std=c11", "-O2", "-I", args.core / "runtime", "-c", c, "-o", o)
        obj.append(o)
    exe = d / "ffmpeg"
    link_client(surface, exe, obj, replace_png=True)
    results = {}
    for name in ("c6-d8-adam0.png", "c6-d8-adam1.png", "apng-offset0-adam0.apng", "apng-offset1-adam1.apng"):
        got = decode(exe, imagesdir / name, "rgba", name.endswith(".apng"), probe_stream=False)
        retain_result(evidence / "refusal-images", name, got)
        assert got.returncode and not got.stdout, (name, got.returncode, len(got.stdout))
        results[name] = {"exit":got.returncode, "output_bytes":len(got.stdout)}
    no_paeth = d / "none.png"
    no_paeth.write_bytes(SIGNATURE + chunk(b"IHDR", struct.pack(">IIBBBBB",2,1,8,0,0,0,0))
                         + chunk(b"IDAT",zlib.compress(bytes([0,9,173]))) + chunk(b"IEND",b""))
    got = decode(exe, no_paeth, "gray", probe_stream=False)
    retain_result(evidence / "refusal-images", no_paeth.name, got)
    assert got.returncode == 0 and got.stdout == bytes([9,173])
    return dict(refused=results, none_filter_pixels=list(got.stdout))


def check(args):
    evidence = Path(tempfile.mkdtemp(prefix="check-evidence-", dir=args.out))
    invocation = dict(argv=[sys.executable, *sys.argv], cwd=str(Path.cwd()),
                      out=str(args.out), nativeC=str(args.core / ".lake/build/bin/nativeC"),
                      core=str(args.core), supplied_core_revision=args.core_revision,
                      supplied_surface_revision=args.surface_revision,
                      compiler_patch=str(args.compiler_patch) if args.compiler_patch else None,
                      cc=args.cc, lake=args.lake, trace_environment={"VIVE_PNG_TRACE":"1"})
    (evidence / "invocation.json").write_text(json.dumps(invocation, indent=2) + "\n")
    print(f"Check evidence: {evidence}", flush=True)
    try:
        results = check_retained(args, evidence)
    except Exception:
        (evidence / "failure.txt").write_text(traceback.format_exc())
        raise
    results["evidence_directory"] = str(evidence)
    (evidence / "results.json").write_text(json.dumps(results, indent=2) + "\n")
    return results


def check_retained(args, evidence):
    compose = args.out / "compose"
    results = json.loads((args.out / "inputs.json").read_text())
    (evidence / "inputs.json").write_bytes((args.out / "inputs.json").read_bytes())
    retain_sources(compose, evidence)
    (evidence / "trace-source").mkdir()
    native = args.core / ".lake/build/bin/nativeC"
    assert native.is_file()
    results.update(ffmpeg_version=RELEASE, ffmpeg_revision=REVISION, platform=platform.platform(),
                   cc=run(args.cc, "--version").decode().splitlines()[0],
                   entry="paeth", core_export="surface_export",
                   native_abi="bool(uint64_t, uint64_t, uint64_t, uint64_t *)")
    stock, core, surface = (args.out / "stock/stock", args.out / "core/vive", args.out / "surface/vive")
    results["source_tokens"] = tokens(compose / "paeth.vive")
    with tempfile.TemporaryDirectory(dir=args.out) as path:
        temp = Path(path)
        results["scalar"] = scalar(args, compose, stock, temp)
        results["builds"] = {name:verify_build(directory, name != "stock")
                             for name, directory in (("stock",stock),("core",core),("surface",surface))}
        results["cross_fate"] = {name:cross_fate(stock, directory) for name, directory in
                                 (("core",core),("surface",surface))}
        results["row_abi"] = {}
        fixtures = {}
        for name, directory in (("core", core), ("surface", surface)):
            work = temp / name; work.mkdir()
            fixtures[name] = images(stock / "ffmpeg", directory / "ffmpeg", work)
            results["row_abi"][name] = row_abi(directory, work, args.cc)
        assert fixtures["surface"] == fixtures["core"]
        results["images"] = fixtures["surface"]
        exe, symbols = traced(args, surface, compose, temp, evidence)
        results["leaf_origin"] = {"module":"surface-paeth.vive", "symbols":symbols}
        results["real_decoder_calls"] = trace_images(exe, fixtures["surface"], temp / "surface", evidence)
        results["refusal_control"] = refused_leaf(args, surface, compose, temp, temp / "surface", evidence)
    return results


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("prepare","check","all"))
    p.add_argument("--out", type=Path, default=OUT)
    p.add_argument("--surface-revision", default=PUBLISHED_FRONTEND)
    p.add_argument("--compiler-patch", type=Path, help="reviewed direct export patch against the specified revision")
    p.add_argument("--core", type=Path, default=ROOT / "core", help="Core project containing the intended nativeC")
    p.add_argument("--core-revision", help="source revision of the supplied compiled Core")
    p.add_argument("--archive", type=Path, default=ROOT / ".research-cache/ffmpeg/n8.1.1.tar.gz")
    p.add_argument("--lake", default="lake")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("-j","--jobs", type=int, default=2)
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    args.out, args.core, args.archive = args.out.resolve(), args.core.resolve(), args.archive.resolve()
    if args.action != "check":
        prepare(args)
    if args.action != "prepare":
        results = check(args)
        report = args.report or args.out / "runtime.json"
        report.write_text(json.dumps(results, indent=2) + "\n")
        print(f"{results['scalar']}; decoder calls {results['real_decoder_calls']}; report {report}")
