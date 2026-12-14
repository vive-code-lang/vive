"""Check the whole transform call, including its first error and all partially written cells."""
import argparse
import ctypes
from itertools import product
from operator import le, lt, ne
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from bench import CFLAGS, frame_source, output, run
from containers import RUSTFLAGS

Word = ctypes.c_uint64
Ptr = ctypes.POINTER(Word)
MASK = (1 << 64) - 1
CC = os.environ.get("CC", "clang")


def control(root, name):
    if name == "cpp":
        obj = root / "transform.o"
        run("clang++", *CFLAGS, "-fPIC", "-std=c++20", "-fno-exceptions", "-fno-rtti",
            "-c", HERE / "transform.cpp", "-o", obj)
    else:
        obj = root / "libtransform.a"
        run("rustc", *RUSTFLAGS, "-Crelocation-model=pic", HERE / "transform.rs", "-o", obj)
    return obj


def native(root, source, output_name, runtime, *flags):
    obj = root / output_name
    run(CC, *CFLAGS, "-fPIC", "-std=c11", "-I", runtime, *flags, "-c", source, "-o", obj)
    return obj


def link(root, objs, symbol, driver, runtime):
    links = [*objs, "-Wl,--gc-sections", "-pthread", "-lm", "-ldl"]
    lib = root / "check.so"
    run(CC, "-shared", f"-Wl,-u,{symbol}", *links, "-o", lib)
    run(CC, native(root, HERE / driver, "driver.o", runtime), *links, "-o", root / "run")
    return lib


def build(root, name, compiler, runtime, source=HERE / "transform.vive"):
    root.mkdir(parents=True, exist_ok=True)
    if compiler:
        c = root / "program.c"
        c.write_text(frame_source(compiler, source, "transform") + (HERE / "adapter.c").read_text())
        full = native(root, c, "transform.o", runtime, "-Dmain=vive_example_main")
        obj = root / "application.o"
        run("ld", "-r", "--gc-sections", "-u", "transform", full, "-o", obj)
    else:
        obj = control(root, name)
    return link(root, [obj], "transform", "driver.c", runtime)


def build_frame(root, name, compiler, runtime, source=HERE / "owned-prefix.vive"):
    root.mkdir(parents=True, exist_ok=True)
    if compiler:
        c = root / "program.c"
        c.write_text(output(compiler, "export", source, "transform_frame", "vive_transform_frame"))
        objs = [native(root, c, "frame.o", runtime)]
    else:
        objs = [native(root, HERE / "frame-control.c", "frame.o", runtime), control(root, name)]
    objs.append(native(root, runtime / "runtime.c", "runtime.o", runtime))
    return link(root, objs, "vive_transform_frame", "frame-driver.c", runtime)


def expected(dest, src, request, copied=0, continues=lt):
    last = 0
    while continues(copied, request):
        if copied >= len(src): return False, (copied, 1, last), dest
        last = (3 * src[copied] + 7) & MASK
        if copied >= len(dest): return False, (copied, 2, last), dest
        dest[copied] = last
        copied += 1
    return True, (copied, 0, last), dest


def verify(fn, d, s, n, oracle=expected):
    src = [((i + 1) * 0xe334942bee981037) & MASK for i in range(s)]
    dst = [0xdeadc0def10bce09] * d
    left, right = 0x248d1, 0xab9a7
    # Both owners have disjoint cells from the same arena allocation.
    arena = (Word * (d + s + 4))(left, *dst, right, left, *src, right)
    ds = (Word * (d + 2)).from_buffer(arena)
    ss = (Word * (s + 2)).from_buffer(arena, (d + 2) * ctypes.sizeof(Word))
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


EQUALITY = "eq {i} {n} -> {done} {body}"


def with_header(source, header):
    def replace(m):
        index, stop, body, done = m.groups()
        return "loop:\n  " + header.format(i=index, n=stop, body=body, done=done)
    return re.sub(r"^loop:\n  lt (\w+) (\w+) -> (\w+) (\w+)$", replace, source, count=1, flags=re.M)


def comparisons(backend, runtime, root):
    original = (HERE / "transform.vive").read_text()
    variants = [
        (EQUALITY, ne), ("eq {n} {i} -> {done} {body}", ne),
        ("le {i} {n} -> {body} {done}", le), ("lt {n} {i} -> {done} {body}", le),
        ("le {n} {i} -> {done} {body}", lt),
    ]
    cases = list(product(range(4), range(4), (0, 1, 2, 3, MASK)))
    for k, (header, continues) in enumerate(variants):
        for start in (0, 1):
            path = root / f"cmp-{k}-{start}.vive"
            path.write_text(with_header(original, header).replace("  set copied 0", f"  set copied {start}"))
            folder = root / path.stem
            fn = load(build(folder, "vive", backend, runtime, path))
            for d, s, n in cases:
                verify(fn, d, s, n, lambda dst,src,limit: expected(dst, src, limit, start, continues))
    return len(variants) * 2 * len(cases)


def exceptional(backend, runtime, root):
    # Two certified stores/loads coexist with a third, genuinely fallible index
    # inside the guarded body. Its first store must survive the fault.
    source = (HERE / "transform.vive").read_text()
    residual = root / "residual.vive"
    residual.write_text(source.replace("  add copied copied 1", "  owner.load last src request else src_short\n  add copied copied 1"))
    lib = build(root / "residual", "vive", backend, runtime, residual)
    def after_store(dst, src, n):
        last = 0
        for i in range(n):
            if i >= len(src): return False, (i, 1, last), dst
            last = (3 * src[i] + 7) & MASK
            if i >= len(dst): return False, (i, 2, last), dst
            dst[i] = last
            if n >= len(src): return False, (i, 1, last), dst
            last = src[n]
        return True, (n, 0, last), dst
    for d, s, n in ((2, 2, 2), (2, 3, 2), (1, 3, 2), (0, 0, 0)):
        verify(load(lib), d, s, n, after_store)

    changed = root / "changed.vive"
    changed.write_text(source.replace("  set copied 0", "  add request request 1\n  set copied 0"))
    lib = build(root / "changed", "vive", backend, runtime, changed)
    verify(load(lib), 2, 2, 2, lambda d,s,n: expected(d, s, n + 1))

    # An edge into the body's interior never took the guard. With zero
    # requested the source explicitly executes the read and store once.
    bypass = root / "bypass.vive"
    bypass.write_text(source.replace("  set last 0\nloop:", "  set last 0\n  eq request 0 -> read loop\nloop:"))
    lib = build(root / "bypass", "vive", backend, runtime, bypass)
    for d, s in [(0, 0), (0, 1), (1, 1)]:
        verify(load(lib), d, s, 0, lambda dst,src,n: expected(dst, src, 1))

    # Reentering the body without testing the incremented cursor invalidates
    # its initial bounds. A complete solution must intersect this backedge.
    inner = root / "inner.vive"
    inner.write_text(source.replace("  jump loop", "  eq copied request -> loop read"))
    lib = build(root / "inner", "vive", backend, runtime, inner)
    verify(load(lib), 2, 2, 3)

    entry = root / "header-at-entry.vive"
    entry.write_text(source.replace("  call transform", "  set copied 0\n  set reason 0\n  set last 0\n  call transform")
        .replace("request:word copied reason last ok", "request:word copied:word reason:word last:word ok")
        .replace("  set copied 0\n  set reason 0\n  set last 0\nloop:", "loop:"))
    lib = build(root / "header-at-entry", "vive", backend, runtime, entry)
    for d, s, n in [(2, 2, 2), (1, 2, 2), (2, 1, MASK)]: verify(load(lib), d, s, n)


def frame_result(words):
    if len(words) < 3: return None
    n, s, d = words[:3]
    if len(words) - 3 < s: return None
    _, (count, reason, last), cells = expected([0] * d, words[3:3+s], n)
    digest = ((reason * 1000003 + count) * 33 ^ last) & MASK
    for v in cells[:count]: digest = (digest * 33 ^ v) & MASK
    return digest


FRAME_DIRECTED = [(), (2, 1), (0, 0, 0), (2, 3, 2, 7, MASK, 9), (4, 2, 3, 7, 9),
                  (4, 3, 2, MASK, 9, 3), (4, 2, 2, 5, 7), (MASK, 2, 2, 5, 7), (1, 2, 2, 5)]


def frame_fn(lib):
    fn = lib.vive_transform_frame
    fn.argtypes, fn.restype = [Ptr, ctypes.c_size_t, Ptr], ctypes.c_bool
    return fn


def check_frame_call(fn, words, want):
    data, out = (Word * len(words))(*words), Word(1729)
    assert (fn(data, len(words), ctypes.byref(out)), out.value, tuple(data)) == (
        want is not None, 1729 if want is None else want, words), words


def verify_frame(path):
    lib = ctypes.CDLL(str(path.resolve()))
    fn = frame_fn(lib)
    cases = list(FRAME_DIRECTED)
    for n, s, d in product((0, 1, 2, 4, MASK), range(5), range(5)):
        payload = tuple((i * 0xe334942bee981037 + 9) & MASK for i in range(s))
        cases.append((n, s, d, *payload, 73))
        if s: cases.append((n, s, d, *payload[:-1]))
    for words in cases:
        check_frame_call(fn, words, frame_result(words))
    configure = lib.vv_rt_config
    configure.argtypes, configure.restype = [ctypes.c_int, ctypes.POINTER(ctypes.c_char_p)], ctypes.c_bool
    for bank in (0, 2, 3):
        flags = (ctypes.c_char_p * 4)(b"probe", b"--deny", str(bank).encode(), b"0")
        assert configure(4, flags)
        check_frame_call(fn, (2, 2, 2, 5, 7), None)
    assert configure(0, None)
    return len(cases) + 3


def frame_raw(source, inputs):
    observed = subprocess.check_output(
        ["lake", "exe", "optimizerBufferReference", source, "transform_frame",
         *(",".join(map(str, words)) for words in inputs)], text=True, cwd=CORE, timeout=60)
    return [None if x == "err" else int(x) for x in observed.splitlines()]


def frame_comparisons(backend, runtime, root):
    source = (HERE / "owned-prefix.vive").read_text()
    for name, header, inclusive in [("equal", EQUALITY, False), ("inclusive", "le {i} {n} -> {body} {done}", True)]:
        variant = root / f"frame-{name}.vive"
        variant.write_text(with_header(source, header))
        lib = build_frame(root / f"frame-{name}", "vive", backend, runtime, variant)
        fn = frame_fn(ctypes.CDLL(str(lib.resolve())))
        wants = [frame_result((words[0] + 1, *words[1:]) if inclusive and words else words) for words in FRAME_DIRECTED]
        assert frame_raw(variant, FRAME_DIRECTED) == wants
        for words, want in zip(FRAME_DIRECTED, wants, strict=True): check_frame_call(fn, words, want)
    return 2 * len(FRAME_DIRECTED)


def owned_prefix(backend, runtime, root):
    source = HERE / "owned-prefix.vive"
    lib = build_frame(root / "owned", "vive", backend, runtime, source)
    cases = verify_frame(lib)
    directed = FRAME_DIRECTED
    assert frame_raw(source, directed) == [frame_result(w) for w in directed]

    # Reenter after changing a live owner's length or only its address.
    reentry = (source.read_text().replace("value reason j ok", "value reason j phase spare ok")
        .replace("  set result 0", "  set result 0\n  set phase 0")
        .replace("  clear j", "  clear j\n  clear phase").replace("finish:\n",
        "finish:\n  eq reason 0 -> phase_test output\nphase_test:\n  eq phase 0 -> replace output\n"
        "replace:\n  set phase 1\n{replace}\n  set i 0\n  jump loop\noutput:\n"))
    refresh_inputs = [(n, 2, 2, 5, 9) for n in (0, 1, 2)]
    variants = [
        ("refresh", "  release dst\n  owner.new dst 1 else free_src", refresh_inputs,
         [frame_result((n, 2, 1, 5, 9)) for n in (0, 1, 2)]),
        # First pass maps 5 to 22. After swapping equal-sized owners the
        # second pass reads 22 and writes 73. Stale addresses give 1810.
        ("swap", "  move src spare\n  move dst src\n  move spare dst", [(1, 1, 1, 5)], [3361]),
    ]
    reentered = 0
    for name, replacement, inputs, expectations in variants:
        program = root / f"{name}.vive"
        program.write_text(reentry.format(replace=replacement))
        lib = build_frame(root / name, "vive", backend, runtime, program)
        fn = frame_fn(ctypes.CDLL(str(lib.resolve())))
        assert frame_raw(program, inputs) == expectations
        for words, expect in zip(inputs, expectations, strict=True): check_frame_call(fn, words, expect)
        reentered += len(inputs)

    # Both forked children do real work in their own part of the frame before
    # the first snapshot. The joined request and source determine the result.
    forked = root / "forked.vive"
    body = source.read_text().replace("err data:owner result:word\n", "err data:owner result:word !{spawn}\n", 1)
    forked.write_text(body.replace("loop:\n", "  fork edit_words advance_request with data result src dst -> loop drop\nloop:\n", 1) + """
proc edit_words in data:owner result:word src:owner dst:owner ok = err =
  owner.store src 0 17 else failed
  return ok
failed:
  return err
end
proc advance_request in request:word sl:word dl:word i:word value:word reason:word j:word ok = err =
  add request request 1
  return ok
end
""")
    fork_lib = build_frame(root / "forked", "vive", backend, runtime, forked)
    fn = frame_fn(ctypes.CDLL(str(fork_lib.resolve())))
    fork_inputs = [(1, 2, 1, 5, 9), (0, 2, 2, 5, 9), (MASK, 2, 2, 5, 9), (1, 0, 2)]
    expectations = [frame_result(((n + 1) & MASK, s, d, 17, 9)) if s else None for n,s,d,*_ in fork_inputs]
    assert frame_raw(forked, fork_inputs) == expectations
    for words, expect in zip(fork_inputs, expectations, strict=True): check_frame_call(fn, words, expect)
    return cases + reentered + len(fork_inputs), len(directed) + reentered + len(fork_inputs)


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
        print("Residual failure, changed limit, unguarded entry and interior backedge matched")
        print(f"{comparisons(args.backend.resolve(), args.runtime.resolve(), root)} comparison and endpoint cases matched")
        cases, raw = owned_prefix(args.backend.resolve(), args.runtime.resolve(), root)
        print(f"{cases} post-allocation ABI inputs matched the oracle; {raw} also matched raw Core")
        print(f"{frame_comparisons(args.backend.resolve(), args.runtime.resolve(), root)} comparison exports matched raw Core")
