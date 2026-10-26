"""Exercise scoped reads through the Values checker, reference and native C export."""
import ctypes
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE / ".lake/build/bin"
SOURCE = CORE / "examples/read-span.vive"
MAX = (1 << 64) - 1


def check_rejections(temp):
    source = SOURCE.read_text()
    call = "  call dispatch view mode out else borrowed"
    cases = [
        (source.replace(call, "  owner.store data 0 99 else borrowed\n" + call), "has a live read span"),
        (source.replace(call, "  drop data\n" + call), "has a live read span"),
        (source.replace("  span.load index view 0", "  owner.load index view 0"), "expected owner"),
        (source + "record Escape value:buffer<span>\n", "cannot be stored"),
        (source.replace("locals data:owner view:span", "locals data:owner view:span stash:slots<span>"),
         "cannot be stored"),
        ("import storage\nproc swap in a:span b:span ok a b err a b\n"
         "  locals t:span\n  move a t\n  move b a\n  move t b\n  return ok\nend\n", "cannot be moved"),
    ]
    for i, (program, reason) in enumerate(cases):
        path = temp / f"reject{i}.vive"
        path.write_text(program)
        p = subprocess.run([BIN / "vive", "check", path], capture_output=True, text=True)
        assert p.returncode == 1 and reason in p.stderr, (i, p.stdout, p.stderr)
        if reason == "cannot be stored":
            line = next(n for n, text in enumerate(program.splitlines(), 1) if "<span>" in text)
            assert f"{path}:{line}:" in p.stderr, p.stderr


def check_calls(temp):
    native = BIN / "nativeC"
    unit = subprocess.check_output([native, "export", SOURCE, "query", "vive_query"])
    (temp / "query.c").write_bytes(unit)
    lib = temp / "span.so"
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O3", "-flto", "-fPIC", "-shared",
                    "-I", CORE / "runtime", "-I", temp, HERE / "host.c", "-o", lib], check=True)
    call = ctypes.CDLL(str(lib)).observed_query
    word = ctypes.c_uint64
    call.argtypes = [word] * 5 + [ctypes.c_bool, ctypes.POINTER(word)]
    call.restype = ctypes.c_bool
    cases = [(3, 0, 1, 2, 0), (99, 0, 1, 2, 0), (99, 1, 1, 2, 0),
             (99, 2, 1, 2, 0), (99, 0, 4, 0, 1), (99, 0, 4, 0, 0),
             (99, 0, MAX, 1, 1), (99, 0, 1, MAX, 1), (99, 0, 1, 2, 2)]
    for args in cases:
        prefix, selector, start, count, mode = args
        for deny in (False, True):
            cells = [prefix, selector, 8, 13]
            span = cells[start:start+count]
            expected = None
            fault = False
            if not deny and start + count <= len(cells):
                if mode == 2:
                    fault = True
                elif mode == 1:
                    expected = len(span)
                elif span and span[0] < len(span):
                    expected = span[span[0]]
            dest = word(MAX)
            ok = call(*args, deny, ctypes.byref(dest))
            assert ok == (expected is not None) and dest.value == (expected if ok else MAX), args
            flags = ["--deny-allocation", "0"] if deny else []
            ref = subprocess.run([native, "reference", SOURCE, "query", *map(str, args), *flags],
                                 capture_output=True, text=True)
            if fault:
                assert ref.returncode == 1 and "fault in value procedure" in ref.stderr, ref.stderr
            else:
                assert ref.returncode == 0, ref.stderr
                assert json.loads(ref.stdout) == {"status": "ok" if ok else "err", "result": expected}
    print(f"{len(cases) * 2} reference/native calls with exact allocation and release counts")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        temp = Path(directory)
        check_rejections(temp)
        check_calls(temp)
