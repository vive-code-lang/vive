"""Exercise inferred static calls in the declarations, reference and Clang entry points."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
WORD = ctypes.c_uint64
MAX_WORD = 2**64 - 1

CASES = {
    ("order", "scan_ascending"): [
        ((3, 1, 2, 3, 0, 77), 1), ((3, 1, 2, 3, 3, 77), 0),
        ((3, 1, 2, 3, 0, 2), None), ((4, 1, 2, 3, 0, 77), None)],
    ("order", "scan_descending"): [
        ((3, 1, 2, 3, 0, 77), 0), ((3, 1, 2, 3, 3, 77), 1),
        ((0, 5, 5, 5, 0, 5), 1)],
    ("table", "calc"): [((0,), 1), ((3,), 4), ((4,), 5), ((MAX_WORD,), 0)],
    ("ordering", "compare_pair"): [
        ((1, 9, 2, 3), 0), ((1, 9, 1, 9), 1), ((1, 9, 1, 3), 2)],
    ("ordering", "constant_order"): [((0,), 0), ((1,), 1), ((2,), 2)],
    ("effects", "worker_sum"): [((0, 35), 42), ((1, MAX_WORD), 6)],
}


def run(*args):
    return subprocess.check_output(args, text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    tools = parser.parse_args().bin_dir
    os.environ["VIVE_STDLIB"] = str(CORE / "std")
    declarations = json.loads(run(tools / "declarations", HERE / "order.vive"))
    visible = {p["name"]: p for p in declarations["procedures"]}
    assert "rank" not in visible
    assert [(policy["name"], element["kind"]) for policy, element in
            visible["compare_by"]["methodBindings"]] == [("Ascending", "word"), ("Descending", "word")]

    with TemporaryDirectory() as directory:
        temp = Path(directory)
        sources = []
        for module, proc in CASES:
            source = temp / (proc + ".c")
            source.write_text(run(tools / "nativeC", "export", HERE / (module + ".vive"), proc, "vive_" + proc))
            sources.append(source)
        library = temp / "methods.so"
        subprocess.run([os.environ.get("CLANG", "clang"), "-O3", "-shared", "-fPIC", "-pthread",
                        "-std=c11", "-I", CORE / "runtime", *sources, "-o", library], check=True)
        dll = ctypes.CDLL(str(library))
        for (module, proc), cases in CASES.items():
            f = getattr(dll, "vive_" + proc)
            f.argtypes = [WORD] * len(cases[0][0]) + [ctypes.POINTER(WORD)]
            f.restype = ctypes.c_bool
            for inputs, want in cases:
                observed = json.loads(run(tools / "nativeC", "reference", HERE / (module + ".vive"),
                                          proc, *map(str, inputs)))
                assert observed == {"status": "ok" if want is not None else "err", "result": want}
                out = WORD(0xFEED)
                assert f(*inputs, ctypes.byref(out)) == (want is not None)
                assert out.value == (0xFEED if want is None else want)

        effects = (HERE / "effects.vive").read_text()
        for before, after, diagnostic in [
            ("ticket:Ticket policy:ref<Fast>", "ticket:Ticket policy:ref<Risk>", "has no implicit disposer"),
            ("p:Fast borrow:ref<Fast>", "p:Risk borrow:ref<Risk>", "parallel worker 'worker' can fault"),
        ]:
            source = temp / "refusal.vive"
            source.write_text(effects.replace(before, after))
            result = subprocess.run([tools / "vive", "check", source], text=True, capture_output=True)
            assert result.returncode == 1 and diagnostic in result.stderr, result.stderr
        source = temp / "outside.vive"
        ordering = os.path.relpath(CORE / "std/ordering.vive", temp)
        source.write_text(f"import {ordering}\nproc fabricate in tag:word out?:Ordering ok out err tag\n"
                          "  pack out tag\n  return ok\nend\n")
        result = subprocess.run([tools / "vive", "check", source], text=True, capture_output=True)
        assert result.returncode == 1 and "private to its module" in result.stderr, result.stderr
    print("Static sorting, table evaluation, worker selection and resource custody passed.")


if __name__ == "__main__":
    main()
