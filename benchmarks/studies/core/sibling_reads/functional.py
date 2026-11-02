"""Exercise the six generated C programs on the recorded host ABI."""
import ctypes as ct
from pathlib import Path
import struct
import subprocess

U64 = ct.c_uint64
WORD = ct.POINTER(U64)
SPAN = (ct.c_void_p, ct.c_size_t)
SCALARS = {"resource": ((0,), (17,), (2**64-1,)), "worker": ((2, 7), (0, 0), (2**64-1, 1)),
           "chunks": ((1, 0, 1), (0, 2, 0), (0, 0, 0)), "source-control": ((),)}


def outcomes(cc, source, runtime, name, output):
    library = output / (name + ".so")
    subprocess.run([cc, "-O2", "-std=c11", "-shared", "-fPIC", "-pthread", "-I", runtime, source,
                    Path(__file__).with_name("hooks.c"), "-o", library], check=True)
    lib = ct.CDLL(str(library))
    fn = lib.vive_probe
    fn.restype = ct.c_bool
    if name in SCALARS:
        fn.argtypes = [U64] * len(SCALARS[name][0]) + [WORD]
        result = []
        for args in SCALARS[name]:
            value = U64(0xF00D)
            ok = fn(*args, ct.byref(value))
            result.append([ok, value.value])
        return result
    wide = name == "wide"
    fn.argtypes = [*SPAN, *SPAN, U64, U64] + ([U64] if wide else []) + [WORD]
    lib.reset_hooks.argtypes = [U64]
    lib.hook_count.restype = U64
    lib.hook_value.argtypes = [U64]
    lib.hook_value.restype = U64
    words = (5, 2, 5, 1, 2, 0, 7)
    data = struct.pack("<7Q", *words)
    result = []
    for length, cut, deny, out_length in ((7, 2, 2**64-1, 56), (7, 2, 3, 56), (7, 8, 2**64-1, 56),
                                          (7, 0, 2**64-1, 8), (0, 0, 2**64-1, 0)):
        target = ct.create_string_buffer(b"\xA5" * 56, 56)
        value = U64(0xF00D)
        lib.reset_hooks(deny)
        args = (data, len(data), target, out_length, length, cut)
        ok = fn(*args, *((deny,) if wide else ()), ct.byref(value))
        result.append([ok, value.value, target.raw.hex(), [lib.hook_value(i) for i in range(lib.hook_count())]])
    return result
