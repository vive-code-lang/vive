"""Check the whole transform call, including its first error and all partially written cells."""
import argparse
import ctypes
from itertools import product
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from bench import CFLAGS, output, run
from containers import RUSTFLAGS

Word = ctypes.c_uint64
Ptr = ctypes.POINTER(Word)
MASK = (1 << 64) - 1


def build(root, name, compiler, runtime, source=HERE / "transform.vive"):
    root.mkdir(parents=True, exist_ok=True)
    cflags = [*CFLAGS, "-fPIC", "-std=c11", "-I", runtime]
    if compiler:
        c = root / "program.c"
        c.write_text(output(compiler, source) + (HERE / "adapter.c").read_text())
        obj = root / "transform.o"
        run("clang", *cflags, "-Dmain=vive_example_main", "-c", c, "-o", obj)
        # Retain the entry wrapper and any private procedures it calls.
        run("ld", "-r", "--gc-sections", "-u", "transform", obj, "-o", root / "application.o")
        obj = root / "application.o"
    elif name == "cpp":
        obj = root / "transform.o"
        run("clang++", *CFLAGS, "-fPIC", "-std=c++20", "-fno-exceptions", "-fno-rtti",
            "-c", HERE / "transform.cpp", "-o", obj)
    else:
        obj = root / "libtransform.a"
        run("rustc", *RUSTFLAGS, "-Crelocation-model=pic", HERE / "transform.rs", "-o", obj)
    links = [obj, "-Wl,--gc-sections", "-pthread", "-lm", "-ldl"]
    lib = root / "check.so"
    run("clang", "-shared", "-Wl,-u,transform", *links, "-o", lib)
    run("clang", *cflags, "-c", HERE / "driver.c", "-o", root / "driver.o")
    run("clang", root / "driver.o", *links, "-o", root / "run")
    return lib


def expected(dest, src, request):
    copied = last = 0
    while copied < request:
        if copied == len(src): return False, (copied, 1, last), dest
        last = (3 * src[copied] + 7) & MASK
        if copied == len(dest): return False, (copied, 2, last), dest
        dest[copied] = last
        copied += 1
    return True, (copied, 0, last), dest


def verify(fn, d, s, n, oracle=expected):
    src = [((i + 1) * 0xe334942bee981037) & MASK for i in range(s)]
    dst = [0xdeadc0def10bce09] * d
    left, right = 0x248d1, 0xab9a7
    ds, ss = (Word * (d + 2))(left, *dst, right), (Word * (s + 2))(left, *src, right)
    result = (Word * 5)(left, MASK, MASK, MASK, right)
    def body(arr): return ctypes.cast(ctypes.byref(arr, ctypes.sizeof(Word)), Ptr)
    got = fn(body(ds) if d else None, d, body(ss) if s else None, s, n, body(result))
    ok, state, cells = oracle(dst, src, n)
    assert (got, tuple(result), list(ds), list(ss)) == (ok, (left, *state, right), [left, *cells, right], [left, *src, right]), (d, s, n)


def load(library):
    fn = ctypes.CDLL(str(library.resolve())).transform
    fn.argtypes, fn.restype = [Ptr, ctypes.c_size_t, Ptr, ctypes.c_size_t, Word, Ptr], ctypes.c_bool
    return fn


def verify_all(lib):
    fn = load(lib)
    sizes = (0, 1, 2, 3, 7, 15, 16, 17, 33, 64)
    for d, s, n in product(sizes, sizes, (*sizes, MASK)):
        verify(fn, d, s, n)
    return len(sizes)**2 * (len(sizes) + 1)


def exceptional(backend, runtime, root):
    # Two certified stores/loads coexist with a third, genuinely fallible index
    # inside the guarded body. Its first store must survive the fault.
    source = (HERE / "transform.vive").read_text()
    residual = root / "residual.vive"
    residual.write_text(source.replace("  add copied copied 1", "  load last src request else src_short\n  add copied copied 1"))
    lib = build(root / "residual", "vive", backend, runtime, residual)
    def after_store(dst, src, n):
        dst[0] = (3 * src[0] + 7) & MASK
        return False, (0, 1, dst[0]), dst
    verify(load(lib), 2, 2, 2, after_store)
    emitted = (root / "residual/program.c").read_text()
    assert "__builtin_assume_separate_storage" in emitted
    assert len(re.findall(r"if \(w\[2\] >= length_1\)", emitted)) == 2

    changed = root / "changed.vive"
    changed.write_text(source.replace("  set copied 0", "  add request request 1\n  set copied 0"))
    lib = build(root / "changed", "vive", backend, runtime, changed)
    verify(load(lib), 2, 2, 2, lambda d,s,n: expected(d, s, n + 1))
    assert "__builtin_assume_separate_storage" not in (root / "changed/program.c").read_text()


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--backend", type=Path, default=CORE / ".lake/build/bin/nativeC")
    cli.add_argument("--runtime", type=Path, default=CORE / "runtime")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-loop-") as tmp:
        root = Path(tmp)
        lib = build(root / "vive", "vive", args.backend.resolve(), args.runtime.resolve())
        print(f"{verify_all(lib)} native length triples matched the scalar oracle")
        exceptional(args.backend.resolve(), args.runtime.resolve(), root)
        print("Residual fast-body failure and invalidated entry bound matched")
