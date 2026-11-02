"""Count real allocations, denials, releases and payloads independently of latency."""
import csv
import sys
from common import HISTORY, history


def choice(b, mode):
    src = HISTORY / "resource/escaping-choice/cost"
    model = history("choice_table_model", "resource/escaping-choice/cost/measure.py")
    public = b.object(b.export("public_table", src / "table.vive", "choice_table"), "public-table")
    b.run([b.args.lean, "--run", src.parent / "Inline.lean", "Row", "One", "Two", b.out / "row.h"])
    inline = b.object(src / "inline.c", "inline", flags=["-I", b.out])
    cpp = b.object(src / "control.cpp", "cpp", cpp=True)
    rust = b.rust_library(src / "control.rs", "rust")
    seed = 0x9e3779b97f4a7c15
    if mode == "scalar":
        flat = [b.object(src / "flat.c", "conditional"),
                b.object(src / "flat.c", "eager", flags=["-DEAGER"])]
        driver = b.object(src / "driver.c", "driver", flags=["-DFLAT_CONTROL"])
        exe = b.link("scalar", [driver, inline, *flat, cpp, rust], cpp=True)
        rows = []
        for n, calls in [(4096, 8), (65536, 2)]:
            for pattern in (0, 1, 2):
                for arm, name in enumerate(("inline", "conditional", "eager", "rust")):
                    for repeat in range(3):
                        word, wall, cpu, start, stop = map(int, b.run([exe],
                            input=f"{arm} {n} {seed + repeat} {pattern} {calls} -1\n").stdout.split())
                        if word != model.oracle(n, seed + repeat, pattern)[0]:
                            raise ValueError("flat tagged row changed the digest")
                        rows.append(dict(implementation=name, rows=n, pattern=pattern, calls=calls,
                                         wall_ns=wall, thread_ns=cpu, cpu_start=start, cpu_end=stop))
        return rows
    driver = b.object(src / "driver.c", "driver", flags=["-DALLOCATION_AUDIT"])
    audit = b.object(src / "audit-new.cpp", "audit-new", cpp=True)
    exe = b.link("audit", [driver, public, inline, cpp, rust, audit,
                          "-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free"], cpp=True)
    rows = []
    for arm, name in enumerate(model.ARMS):
        for n in (0, 8, 512, 4096):
            # Discover current counts on the successful path so a real layout
            # improvement is reported, rather than rejected as a stale golden.
            for deny in [-1, *([0, 1] if n == 8 else [])]:
                ok, word, attempts, acquired, freed, size = map(int, b.run(
                    [exe], input=f"{arm} {n} {seed} 2 1 {deny}\n").stdout.split())
                if deny < 0:
                    expected_attempts = attempts
                expected_ok = deny < 0 or deny >= expected_attempts
                expected = model.oracle(n, seed, 2)[0] if expected_ok else 413
                if bool(ok) != expected_ok or word != expected or acquired != freed:
                    raise ValueError(f"{name}: wrong digest, denial or unbalanced release")
                rows.append(dict(implementation=name, rows=n, denial=deny, ok=bool(ok),
                                 attempts=attempts, acquired=acquired, freed=freed, requested_bytes=size))
    return rows


def set_heap(b):
    src = HISTORY / "owned-collections"
    sys.path.insert(0, str(src))
    audit = history("owned_set_heap", "owned-collections/set_heap.py")
    b.object(b.export("owned_set", src / "set.vive", "set_run"), "set")
    b.object(src / "collections.cpp", "cpp", cpp=True)
    b.rust_library(src / "collections.rs", "rust")
    report = b.out / "set-heap.tsv"
    audit.check(b.out, report, sizes=(32, 512), cc=b.cc, cxx=b.cxx)
    with report.open() as stream:
        return [{key: value if key == "app" else int(value) for key, value in row.items()}
                for row in csv.DictReader(stream, delimiter="\t")]
