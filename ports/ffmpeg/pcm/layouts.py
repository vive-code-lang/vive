"""Compare a layout-parameterized PCM library with its original 21 checked map declarations."""
import argparse
import itertools
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from pcm import build, check

FIXED_COMMIT = "78e39b8cf104a94437d11b457ddf96b4c22c33b2"


def edge_cases(compiler, tmp):
    header = """import storage
layouts Orders little:u16le big:u16be
private proc ident in x:word ok = err =
  return ok
end
map sentinel u8 u8 ident
"""
    cases = {"unknown set": "map m_{O} inplace O:Nothing ident",
             "unknown tag": "map m_{Other} O:Orders O ident",
             "duplicate parameter": "map m_{O} O:Orders O:Orders ident",
             "duplicate expanded name": "map m O:Orders O ident",
             "reserved parameter": "map m_{u8} inplace u8:Orders ident",
             "unknown member layout": "layouts U a:u17be",
             "duplicate member tag": "layouts U a:u8 a:u16le",
             "duplicate set": "layouts Orders a:u8",
             "empty set": "layouts U"}
    source = tmp / "edge.vive"
    for case, decl in cases.items():
        source.write_text(header + decl + "\n")
        run = subprocess.run([compiler, "export", source, "sentinel", "vive_sentinel"], capture_output=True)
        assert run.returncode, (case, run.stderr)
    duplicate = tmp / "public_orders.vive"
    duplicate.write_text("import storage\nlayouts Orders x:u8\n")
    source.write_text(header + "import public_orders.vive\n")
    duplicate_check = subprocess.run([compiler, "export", source, "sentinel", "vive_sentinel"], capture_output=True)
    assert duplicate_check.returncode and b"duplicate layout set" in duplicate_check.stderr
    private = "private map hidden_{O} inplace O:Orders ident"
    source.write_text(header + private + "\n")
    run = subprocess.run([compiler, "export", source, "hidden_big", "vive_hidden"], capture_output=True)
    assert run.returncode and b"private" in run.stderr.split(b":")[-1], run.stderr
    # A repeated parameter chooses the same order at both endpoints; reverse and inplace retain their own modes.
    source.write_text(header + "map coupled_{O} reverse O:Orders O ident\nmap inplace_{O} inplace O:Orders ident\n")
    cc = os.environ.get("CC", "cc")
    objects = []
    for name in ("coupled_little", "coupled_big", "inplace_little", "inplace_big"):
        c = tmp / (name + ".c")
        with c.open("wb") as out:
            subprocess.run([compiler, "export", source, name, "vive_" + name], stdout=out, check=True)
        objects.append(c)
    shared = tmp / "edges.so"
    subprocess.run([cc, "-dynamiclib" if sys.platform == "darwin" else "-shared", "-fPIC", "-O2",
                    "-I", compiler.parents[3] / "runtime", *objects, "-o", shared], check=True)
    import ctypes as ct
    lib = ct.CDLL(str(shared))
    for suffix in ("little", "big"):
        src, dst = (ct.c_ubyte * 4)(1, 2, 3, 4), (ct.c_ubyte * 4)()
        out = ct.c_uint64()
        reverse, inplace = getattr(lib, "vive_coupled_" + suffix), getattr(lib, "vive_inplace_" + suffix)
        reverse.restype = inplace.restype = ct.c_bool
        assert reverse(src, 4, dst, 4, ct.byref(out)) and bytes(dst) == bytes((3, 4, 1, 2)) and out.value == 4
        assert inplace(src, 4, ct.byref(out)) and bytes(src) == bytes((1, 2, 3, 4)) and out.value == 4
        out.value = 999
        assert not reverse(src, 3, dst, 4, ct.byref(out)) and bytes(dst) == bytes((3, 4, 1, 2)) and out.value == 999
    return {"rejected": sorted((*cases, "duplicate imported public set", "private host entry")), "coupled_reverse_and_inplace_exports": len(objects)}


def wall_time(arms, blocks):
    orders = list(itertools.permutations(arms))
    def measure(name):
        compiler, source = arms[name]
        start = time.perf_counter_ns()
        for entry in build.MAPS:
            subprocess.run([compiler, "export", source, entry, "vive_" + entry],
                           stdout=subprocess.DEVNULL, cwd=compiler.parents[3], check=True)
        return round((time.perf_counter_ns() - start) / 1e6, 3)
    for name in arms:
        measure(name)
    rows = []
    for block in range(blocks):
        for pos, name in enumerate(orders[block % len(orders)]):
            load = list(os.getloadavg())
            rows.append({"block": block, "position": pos, "variant": name,
                         "milliseconds": measure(name), "load_one_five_fifteen": load})
    return {"rows": rows, "median_ms": {n: statistics.median(r["milliseconds"] for r in rows if r["variant"] == n)
                                       for n in arms}}


def run(a):
    import tiktoken
    frozen, candidate = a.fixed_core.resolve(), a.candidate_core.resolve()
    source, libsets, ffmpeg = a.source.resolve(), a.layout_sets.resolve(), a.ffmpeg.resolve()
    cc = os.environ.get("CC", "cc")
    exe = ".lake/build/bin/nativeC"
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        fixed = tmp / "linear.vive"
        fixed.write_bytes(subprocess.check_output(["git", "show", FIXED_COMMIT + ":ports/ffmpeg/pcm/linear.vive"], cwd=HERE))
        enc = ("o200k_base", "cl100k_base")
        result = {"fixed_producer_revision": FIXED_COMMIT, "fixed_compiler_revision": a.fixed_revision,
                  "tokenizer_version": tiktoken.__version__,
                  "tokens": {n: {key: len(tiktoken.get_encoding(key).encode(f.read_text())) for key in enc}
                             for n, f in (("fixed", fixed), ("family", source), ("library", libsets))},
                  "syntax": edge_cases(candidate / exe, tmp)}
        for impl, core, src in (("fixed", frozen, fixed), ("candidate", candidate, source)):
            build.library(tmp / impl / "link", core / exe, cc, core / "runtime", src)
        output = tmp / "candidate" / "link"
        sizes = {}
        for ext in (".c", ".o"):
            for name in build.MAPS:
                subprocess.run(["cmp", tmp / "fixed/link" / (name + ext), output / (name + ext)], check=True)
            sizes[ext] = sum((output / (n + ext)).stat().st_size for n in build.MAPS)
        result["identical_emission"] = {"exports": len(build.MAPS), "bytes": sizes}
        archive = output / "libvive_linear_pcm.a"
        clients = [check.client(ffmpeg / "stock", tmp / "stock"),
                   check.client(ffmpeg / "vive", tmp / "production", archive),
                   check.client(ffmpeg / "hooks/vive", tmp / "hooks", archive)]
        result["codecs"] = [check.registered(n, clients) for n in build.PACKED + build.PLANAR]
        result["spans"] = check.spans(tmp / "candidate", tmp)
        result["source_only_perturbation"] = check.changed_scalars(ffmpeg / "vive", candidate, tmp, clients[1], source)
        if a.blocks:
            result["compile_time"] = wall_time({"fixed": (frozen / exe, fixed), "new-fixed": (candidate / exe, fixed),
                                                "family": (candidate / exe, source)}, a.blocks)
        a.out.write_text(json.dumps(result, indent=2) + "\n")
    print(f"Verified {len(build.MAPS)} identical exports and {len(result['codecs'])} codec pairs.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--fixed-core", type=Path, required=True)
    p.add_argument("--fixed-revision", default="fc5d5d5307b5efda65744ae73528238c06740a34")
    p.add_argument("--candidate-core", type=Path, required=True)
    p.add_argument("--source", type=Path, default=HERE / "linear.vive")
    p.add_argument("--layout-sets", type=Path, default=build.CORE / "std/byte_layouts.vive")
    p.add_argument("--ffmpeg", type=Path, required=True)
    p.add_argument("--blocks", type=int, default=0)
    p.add_argument("--out", type=Path, required=True)
    run(p.parse_args())
