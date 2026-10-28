"""Compare scalar storage, byte views and foreign-call boundaries to checked Values."""
import argparse
import ctypes as C
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
POINT = CORE / "design/ieee/consumers/point.vive"
SOURCE = HERE / "boundary.vive"
U64 = C.c_uint64
BYTE = C.c_uint8
SENTINEL = 0xdeadfacebadc0ffe


def point_cases():
    for width in (4, 8):
        sign = 1 << (8 * width - 1)
        inf = 0x7f800000 if width == 4 else 0x7ff0000000000000
        quiet = 1 << (22 if width == 4 else 51)
        for big in (0, 1):
            for bits in (0, sign, 1, inf, inf | 1, sign | inf | 1, sign | inf | quiet | 5):
                data = bytes([37] * width) + bits.to_bytes(width, "big" if big else "little")
                for n, m, selector in ((len(data), width, (1 << 32) + 1),
                                       (len(data) - 1, width, 1 << 32),
                                       (len(data), width - 1, 1 << 32),
                                       (len(data), width, (1 << 64) - 1)):
                    yield data[:n], bytes([91] * m), selector, width, big


def view(data):
    return ",".join(map(str, data))


def run_tests(work, lean):
    work.mkdir(parents=True, exist_ok=True)
    generated = work / "generated"
    generated.mkdir(exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(CORE / ".lake/build/lib/lean"), LEAN_SYSROOT=str(lean.parents[1]))
    journal = []

    def run(label, args, data=None, status=0):
        args = list(map(str, args))
        p = subprocess.run(args, cwd=CORE, env=env, input=data, capture_output=True)
        journal.append({"label": label, "argv": args, "cwd": str(CORE), "exit": p.returncode})
        for stream in ("stdout", "stderr"):
            (work / f"{label}.{stream}").write_bytes(getattr(p, stream))
        (work / "commands.json").write_text(json.dumps(journal, indent=2) + "\n")
        if p.returncode != status:
            raise RuntimeError((label, p.returncode, p.stdout[-800:], p.stderr[-1200:]))
        return p

    native = CORE / ".lake/build/bin/nativeC"
    checker = CORE / ".lake/build/bin/vive"
    run("export", [native, "export-many", SOURCE, generated, "vector_bits", "vive_vector_bits",
                   "import_after_write", "vive_import_after_write", "after_callback", "vive_after_callback",
                   "--trust-foreign-module", SOURCE])
    (generated / "vive_point.c").write_bytes(run("point", [native, "export", POINT, "swr_point_float_one", "vive_point"]).stdout)
    roots = HERE / 'sqrt.vive'
    run("sqrt-export", [native, "export-many", roots, generated, "root32", "vive_root32", "root64", "vive_root64"])
    for symbol in ("sqrt", "sqrtf"):
        provider = work / f"provider-{symbol}.vive"
        provider.write_text(
            f"import storage\nprivate foreign trusted nounwind proc raw c {symbol} in n:word ok = err =\n"
            "proc scalar in n:word out?:word ok = out err =\n  call raw n ?\n  set out n\n  return ok\nend\n"
            "proc mixed in n:word out?:word ok = out err =\n  locals x:f32\n  fp.from_bits x n ?\n"
            "  fp.sqrt x x\n  call raw n ?\n  fp.bits out x\n  return ok\nend\n")
        for label, args in [
            ("single", ["export", provider, "mixed", "vive_mixed"]),
            ("grouped", ["export-local", roots, "root32", "vive_root", "--from",
                         provider, "scalar", "vive_scalar"]),
        ]:
            error = run(f"reserved-{symbol}-{label}", [native, *args, "--trust-foreign-module", provider], status=1)
            assert not error.stdout and b"conflicts with the scalar runtime" in error.stderr

    negative = {
        "sqrt-mixed": ("locals x:f32 y:f64\nfp.from_bits x 0 ?\nfp.sqrt y x", "expected f64"),
        "mixed": ("locals x:f32 y:f64\nfp.from_bits x 0 ?\nfp.from_bits y 0\nfp.add x x y", "expected f32"),
        "same": ("locals x:f32\nfp.from_bits x 0 ?\nfp.convert x x", "different precisions"),
        "unchecked": ("locals x:f32\nfp.from_bits x 8", "requires a failure edge"),
        "word": ("locals x:f64\nfp.from_bits x 0\nadd out x 1", "expected word"),
        "unset": ("locals x:f64\nfp.bits out x", "not definitely live"),
        "leak": ("locals x:f64 t:Ticket\nfp.from_bits x 0\npack t x\ndrop t", "no implicit disposer"),
        "key": ("locals x:f64\nfp.from_bits x 0\ncall keyed<f64> x ?", "key bound"),
        "ord": ("locals x:f64\nfp.from_bits x 0\ncall ordered<f64> x ?", "order bound"),
    }
    for name, (body, text) in negative.items():
        source = work / f"reject-{name}.vive"
        source.write_text("import storage\nresource Ticket value:f64\n"
                          "proc keyed<T:key> in x:T ok x err x\nreturn ok\nend\n"
                          "proc ordered<T:ord> in x:T ok x err x\nreturn ok\nend\n"
                          "proc use in out?:word ok out err -\n" + body + "\nset out 0\nreturn ok\nend\n")
        assert text in run("reject-" + name, [checker, "check", source], status=1).stderr.decode()

    cases = list(point_cases())
    requests = "".join(f"swr_point_float_one b:{view(src)} m:{view(dst)} {sel} {width} {big}\n"
                       for src, dst, sel, width, big in cases).encode()
    probe = CORE / "design/ieee/MachineProbe.lean"
    reference = run("point-reference", [lean, "--run", probe, POINT], requests).stdout.decode().splitlines()
    pairs = [(1 << 31, 1 << 63), (0xff800001, 0x7ff0000000000001), (1, 1), (1 << 32, 7)]
    aggregate = "".join(f"vector_bits {low} {high}\n" for low, high in pairs).encode()
    aggregate_ref = run("aggregate-reference", [lean, "--run", probe, SOURCE], aggregate).stdout.decode().splitlines()
    # Signed zero, the smallest subnormal and rounding in each precision.
    root_cases = [(32, 0x80000000, 0x80000000), (32, 1, 0x1a3504f3),
                  (32, 0x40000000, 0x3fb504f3), (64, 1, 0x1e60000000000000),
                  (64, 0x4000000000000000, 0x3ff6a09e667f3bcd)]
    root_inputs = "".join(f"root{w} {bits}\n" for w, bits, _ in root_cases).encode()
    root_ref = run("sqrt-reference", [lean, "--run", probe, roots], root_inputs).stdout.splitlines()
    assert list(map(int, root_ref)) == [result for _, _, result in root_cases]
    units = sorted(generated.glob("*.c"))
    for cc in ("clang", "gcc"):
        flags = [cc, "-std=c11", "-D_GNU_SOURCE", "-O3", "-march=native", "-I", CORE / "runtime"]
        exe = work / (cc + "-threads")
        run(cc + "-build", [*flags, *units, HERE / "environment.c", "-lm", "-pthread", "-o", exe])
        run(cc + "-threads", [exe])
        if platform.system() == "Linux" and platform.machine() == "x86_64":
            pending = work / (cc + "-pending")
            run(cc + "-pending-build", [*flags, *units, HERE / "pending-x87.c", HERE / "pending-x87.S",
                                        "-lm", "-o", pending])
            run(cc + "-pending", [pending])
        lib = work / (cc + ".so")
        run(cc + "-link", [*flags, "-fPIC", "-shared", *units, HERE / "environment.c", "-lm", "-pthread", "-o", lib])
        dll = C.CDLL(str(lib))
        point = dll.vive_point
        point.argtypes = [C.POINTER(BYTE), C.c_size_t, C.POINTER(BYTE), C.c_size_t, U64, U64, U64, C.POINTER(U64)]
        point.restype = C.c_bool
        rows = []
        for case, expected in zip(cases, reference, strict=True):
            src, dst, sel, width, big = case
            a, b = (BYTE * len(src))(*src), (BYTE * len(dst))(*dst)
            out = U64(SENTINEL)
            ok = point(a, len(a), b, len(b), sel, width, big, C.byref(out))
            actual = "|".join([str(out.value) if ok else "refused", view(a), view(b)])
            assert actual == expected and (ok or out.value == SENTINEL), (cc, case, actual, expected)
            rows.append(actual)
        for width, bits, expected in root_cases:
            root = getattr(dll, f"vive_root{width}")
            root.argtypes = [U64, C.POINTER(U64)]
            root.restype = C.c_bool
            out = U64(SENTINEL)
            assert root(bits, C.byref(out)) and out.value == expected, (cc, width, bits)
        vector = dll.vive_vector_bits
        vector.argtypes = [U64, U64, C.POINTER(U64), C.POINTER(U64)]
        vector.restype = C.c_bool
        for (low, high), expected in zip(pairs, aggregate_ref, strict=True):
            first, second = U64(SENTINEL), U64(SENTINEL)
            ok = vector(low, high, C.byref(first), C.byref(second))
            actual = f"{first.value} {second.value}" if ok else "refused"
            assert actual == expected and (ok or first.value == second.value == SENTINEL)
            rows.append(actual)
        (work / (cc + "-observations.txt")).write_text("\n".join(rows) + "\n")
    print(f"{len(cases)} point transfers, {len(pairs)} aggregate calls and {len(negative)} type rejections")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--work", type=Path, required=True)
    cli.add_argument("--lean", type=Path, default=shutil.which("lean"))
    ns = cli.parse_args()
    run_tests(ns.work.resolve(), Path(ns.lean).resolve())
