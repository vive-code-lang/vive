"""Count extent and view assumptions on the original one-word owning fixture."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from products import HERE, ROOT, SOURCES, build
from run import measure


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_SLICE_EDIT_VISITS", ROOT / ".research-cache/benchmarks/slice-edit-visits")))
    p.add_argument("--cc", default=os.environ.get("CC", "clang"))
    p.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    p.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--output", type=Path)
    a = p.parse_args()
    cache = a.cache.resolve()
    selected = build(cache, "selected", a.cc, a.rustc, a.lake).parent
    rev = SOURCES["selected"]["public"][:9]
    runtime = cache / "sources" / ("issuer-" + rev) / "core/runtime"
    caller = cache / "sources" / ("workload-" + rev) / "core/bench/slice-edit/measure.rs"
    source = (selected / "boxes.c").read_text()
    owner = "static inline bool vv_p_9(vv_type_3 *restrict a0, vv_owner *restrict a1) {"
    view = "  if (a1 > (*a0).len || a2 > (*a0).len - a1 || a3 >= a2) return false;"
    assert source.count(owner) == source.count(view) == 1
    corpus = [r for r in json.loads(gzip.decompress((HERE / "original.json.gz").read_bytes()))["selected"]
              if r["n"] == 65536 and r["boxed"]]
    jobs = []
    for role in ("known-owner-extent", "known-view", "known-owner-and-view"):
        body = source
        if role != "known-view":
            body = body.replace(owner, owner + "\n  __builtin_assume(a1->len == 1);")
        if role != "known-owner-extent":
            body = body.replace(view, "  __builtin_assume(a1 <= a0->len);\n"
                                "  __builtin_assume(a2 <= a0->len - a1);\n  __builtin_assume(a3 < a2);")
        dest = cache / "owner-controls" / role
        dest.mkdir(parents=True, exist_ok=True)
        (dest / "boxes.c").write_text(body)
        subprocess.run([a.cc, "-O3", "-march=x86-64-v3", "-std=c11", "-I", runtime, "-c",
                        dest / "boxes.c", "-o", dest / "boxes.o"], check=True)
        subprocess.run(["ar", "rcs", dest / "libedit.a", selected / "words.o", dest / "boxes.o",
                        selected / "marker.o"], check=True)
        client = dest / "client"
        subprocess.run([a.rustc, "--edition=2024", "-O", "-Ctarget-cpu=x86-64-v3", "-Clinker=" + a.cc,
                        caller, "-L", "native=" + str(dest), "-l", "static=edit", "-o", client], check=True)
        jobs.extend((role, client, row, "vive", dest) for row in corpus)
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        records = list(pool.map(measure, jobs))
    out = a.output or cache / "owner-controls/qualification.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(records, indent=2) + "\n")
    print(f"{len(records)} original full-root digests matched across three source controls")


if __name__ == "__main__":
    main()
