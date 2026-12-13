"""Replay caller-count and DefraDB controls with installed C compilers."""

import argparse
import csv
from pathlib import Path
import subprocess
import tempfile


def command(*args):
    return subprocess.check_output(list(map(str, args)), text=True)


def text_bytes(obj):
    sections = command("size", "-A", "-d", obj).splitlines()
    return sum(int(row.split()[1]) for row in sections if row.startswith(".text"))


def hint(header, symbol, *, worker):
    name = f"vv_rt_local_{len(symbol)}_{symbol}_p_0" if worker else symbol
    declaration = f"static inline bool {name}("
    expected = 2 if worker else 1
    if header.count(declaration) != expected:
        raise ValueError(f"expected {expected} ordinary declarations of {name}")
    return header.replace(declaration, f"static inline __attribute__((always_inline)) bool {name}(")


def sites(count):
    source = ['#include "checked.h"', 'typedef struct { int32_t a[367], b[367], c[367], n[367]; } State;']
    if count == 0:
        source.append("""int other(State *s, unsigned q, unsigned reset) {
    return vive_jls_downscale((uint8_t *)s->a, sizeof s->a, (uint8_t *)s->b, sizeof s->b,
                              (uint8_t *)s->n, sizeof s->n, q, reset, 0);
}""")
    for i in range(count):
        source.append(f"""__attribute__((noinline)) int site_{i}(State *s, unsigned q, unsigned err) {{
    uint64_t value;
    if (!vive_jls_regular((uint8_t *)s->a, sizeof s->a, (uint8_t *)s->b, sizeof s->b,
                          (uint8_t *)s->c, sizeof s->c, (uint8_t *)s->n, sizeof s->n,
                          q + {i}u, 64, 1, err + {i}u, 0, &value))
        return -65536;
    return (int32_t)value;
}}""")
    return "\n".join(source) + "\n"


def render(native, source, names, inline=None):
    pairs = [arg for name in names for arg in (name, "vive_" + name)]
    options = ["--inline-root", inline] if inline else []
    return command(native, "export-local", *options, source, *pairs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, default=Path(__file__).resolve().parents[3], help="built Vive core")
    parser.add_argument("--db-source", type=Path, help="alternate copy of ports/defradb/native_query/borrowed.vive")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--jpeg-header", type=Path, help="prepared checked.h, beside its runtime headers")
    group.add_argument("--jpeg-source", type=Path, help="Vive module defining jls_regular and jls_downscale")
    parser.add_argument("--issued-roots", action="store_true", help="also measure compiler-issued worker inlining for supplied sources")
    parser.add_argument("--output", type=Path, required=True, help="output TSV")
    args = parser.parse_args()
    core = args.core.resolve()
    runtime = core / "runtime"
    native = core / ".lake/build/bin/nativeC"
    db_source = args.db_source or core.parent / "ports/defradb/native_query/borrowed.vive"
    db = render(native, db_source, ["limit_action", "backward_next"])
    cases = [("db", "default", db, runtime)]
    for symbol in ["vive_limit_action", "vive_backward_next"]:
        cases.append(("db", symbol, hint(db, symbol, worker=True), runtime))
        if args.issued_roots:
            issued = render(native, db_source, ["limit_action", "backward_next"], inline=symbol)
            cases.append(("db", "issued-" + symbol, issued, runtime))

    if args.jpeg_header or args.jpeg_source:
        if args.jpeg_header:
            jpeg = args.jpeg_header.read_text()
            include = args.jpeg_header.parent.resolve()
        else:
            jpeg = render(native, args.jpeg_source, ["jls_downscale", "jls_regular"])
            include = runtime
        worker = hint(jpeg, "vive_jls_regular", worker=True)
        wrapper = hint(jpeg, "vive_jls_regular", worker=False)
        both = hint(worker, "vive_jls_regular", worker=False)
        for placement, header in [("default", jpeg), ("root", worker), ("wrapper", wrapper), ("both", both)]:
            cases.append(("jpeg", placement, header, include))
        if args.issued_roots and args.jpeg_source:
            issued = render(native, args.jpeg_source, ["jls_downscale", "jls_regular"], inline="vive_jls_regular")
            cases.append(("jpeg", "issued-root", issued, include))

    with tempfile.TemporaryDirectory(prefix="vive-export-placement-") as tmp, args.output.open("w") as sink:
        work = Path(tmp)
        inputs = {"db": [("borrowed-host", Path(__file__).with_name("db_host.c"))], "jpeg": []}
        for count in [0, 1, 4, 16]:
            source = work / f"sites{count}.c"
            source.write_text(sites(count))
            inputs["jpeg"].append((source.stem, source))

        writer = csv.writer(sink, delimiter="\t", lineterminator="\n")
        writer.writerow(["package", "unit", "compiler", "optimization", "placement", "text_bytes"])
        for package, placement, header, include in cases:
            (work / "checked.h").write_text(header)
            for compiler in ["clang-18", "gcc-13"]:
                for optimization in ["-O3", "-Os"]:
                    flags = [compiler, optimization, "-I", work, "-I", include]
                    if package == "jpeg":
                        flags += ["-std=c17", "-fPIC"]
                    for name, source in inputs[package]:
                        obj = work / "host.o"
                        command(*flags, "-c", source, "-o", obj)
                        if package == "db":
                            exe = work / "host"
                            command(*flags, "-DTEST_POLICIES", source, "-o", exe)
                            if command(exe).strip() != "1512":
                                raise RuntimeError("DefraDB reference comparison failed")
                        writer.writerow([package, name, compiler, optimization, placement, text_bytes(obj)])


if __name__ == "__main__":
    main()
