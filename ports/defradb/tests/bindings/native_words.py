"""Build a checked word-buffer export and call its C ABI."""
import ctypes
import os
from pathlib import Path
import subprocess


def build_export(core, work, source, entry, symbol):
    generated = work / f"{symbol}.c"
    source = Path(__file__).resolve().parents[2] / source
    with generated.open("w") as output:
        subprocess.run([core / ".lake/build/bin/nativeC", "export", source,
                        entry, symbol], stdout=output, check=True)
    library = work / f"{symbol}.so"
    runtime = core / "runtime"
    subprocess.run([os.environ.get("CC", "clang"), "-O2", "-std=c11", "-fPIC", "-shared", "-pthread",
                    f"-I{runtime}", generated, runtime / "runtime.c", "-o", library], check=True)

    library = ctypes.CDLL(str(library))
    function = getattr(library, symbol)
    word_pointer = ctypes.POINTER(ctypes.c_uint64)
    function.argtypes = [word_pointer, ctypes.c_size_t, word_pointer]
    function.restype = ctypes.c_bool
    return library, function


def check_frame(function, values, expected):
    word = ctypes.c_uint64
    frame = (word * len(values))(*values)
    sentinel = 2**64 - 1
    result = word(sentinel)
    assert function(frame, len(frame), ctypes.byref(result)) == (expected is not None), values
    assert result.value == (sentinel if expected is None else expected), (values, result.value)
    assert list(frame) == values


def check_copy_refusal(library, function, values, expected):
    config = library.vive_config
    config.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_char_p)]
    config.restype = ctypes.c_bool
    args = (ctypes.c_char_p * 2)(b"probe", b"--allocation-fails")
    assert config(2, args)
    try:
        check_frame(function, values, None)
    finally:
        assert config(1, args)
    check_frame(function, values, expected)
