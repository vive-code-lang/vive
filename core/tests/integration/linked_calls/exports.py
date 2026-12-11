"""Call linked workers from a C host, including refusal with a saved result."""
import ctypes
import json

from client import CC, FIXTURES, FLAGS, NATIVE, ROOT, RUNTIME, VIVE, replay, run


def exports(work):
    for name, arg, expected in [("increment", 99, 100), ("run_twice", 99, 198), ("run_twice", 100, None)]:
        result = {"status": "err" if expected is None else "ok", "result": expected}
        assert json.loads(run(VIVE, "run", ROOT, name, str(arg))) == result
        assert json.loads(run(NATIVE, "reference", ROOT, name, str(arg))) == result
    units = work / "exports"
    run(NATIVE, "export-many", ROOT, units, "bump", "vive_bump", "run_twice", "vive_twice")
    saved = FIXTURES / "saved-result.vive"
    run(NATIVE, "export-many", saved, units, "saved_result", "vive_saved_result")
    lib = work / "calls.so"
    run(CC, *FLAGS, "-fPIC", "-shared", *sorted(units.glob("*.c")), RUNTIME / "runtime.c", "-o", lib)
    api = ctypes.CDLL(str(lib))
    word = ctypes.c_uint64
    api.vive_twice.argtypes = [word, ctypes.POINTER(word)]
    api.vive_twice.restype = ctypes.c_bool
    api.vive_bump.argtypes = [ctypes.POINTER(word), ctypes.c_size_t, ctypes.POINTER(word)]
    api.vive_bump.restype = ctypes.c_bool
    out = word(0)
    assert api.vive_twice(99, ctypes.byref(out)) and out.value == 198
    assert not api.vive_twice(100, ctypes.byref(out)) and out.value == 198
    api.vive_saved_result.argtypes = [word, word, ctypes.POINTER(word)]
    api.vive_saved_result.restype = ctypes.c_bool
    for divisor, direct, expected in [(2, 0, None), (0, 0, 73), (2, 1, 73), (0, 1, 73)]:
        assert json.loads(run(VIVE, "run", saved, "saved_result", str(divisor), str(direct)))["result"] == expected
        previous = out.value
        assert api.vive_saved_result(divisor, direct, ctypes.byref(out)) == (expected is not None)
        assert out.value == (previous if expected is None else expected)
    backing = (word * 2)(41, 99)
    assert api.vive_bump(backing, 2, ctypes.byref(out)) and out.value == 42
    assert tuple(backing) == (41, 99)
    assert not api.vive_bump(None, 0, ctypes.byref(out)) and out.value == 42

    print("Linked scalar and host ABI results matched on success and refusal")


if __name__ == "__main__":
    replay(exports)
