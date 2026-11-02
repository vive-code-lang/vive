"""Compile the two changed historical kernels and execute their resulting C objects."""

import ctypes
from pathlib import Path
import platform
import subprocess

# These six public blobs match the original application capture at d05223aa7.
SOURCE = "5146bb3302c94ae69131ad4bf9593313152466a0"
MODULES = ("core/std/byte_io.vive", "ports/defradb/unique_index/compare.vive",
           "ports/ffmpeg/wav.vive", "ports/ffmpeg/wav_container.vive",
           "ports/ffmpeg/wav_layout.vive", "ports/ffmpeg/wav_stream.vive")
CASES = (("defra_compare", MODULES[1], "byte_compare"), ("rifx_swap", MODULES[3], "wav_swap_pcm"))


def inputs(repo, work, explicit_storage):
    source = work / "application"
    for module in MODULES:
        path = source / module
        path.parent.mkdir(parents=True, exist_ok=True)
        body = subprocess.check_output(["git", "-C", repo, "show", SOURCE + ":" + module])
        path.write_bytes(body if explicit_storage else body.replace(b"import storage\n", b""))
    return [(name, ["export", source / module, proc, "vive_" + proc]) for name, module, proc in CASES]


def check_library(cc, obj, proc):
    product = obj.with_suffix(".so")
    subprocess.run([cc, "-shared", obj, "-o", product], check=True)
    fn = getattr(ctypes.CDLL(str(product)), "vive_" + proc)
    byte = ctypes.c_uint8
    word = ctypes.c_uint64
    buffer = ctypes.POINTER(byte)
    fn.restype = ctypes.c_bool
    out = word()
    if proc == "byte_compare":
        fn.argtypes = [buffer, ctypes.c_size_t, buffer, ctypes.c_size_t, ctypes.POINTER(word)]
        for left, right, expected in ((b"a", b"ab", 0), (b"\xff", b"\xff", 1), (b"\x80", b"\x7f", 2)):
            a, b = (byte * len(left)).from_buffer_copy(left), (byte * len(right)).from_buffer_copy(right)
            if not fn(a, len(a), b, len(b), ctypes.byref(out)) or out.value != expected:
                raise ValueError(f"{cc} byte_compare returned {out.value} for {left!r}/{right!r}")
        return {"less": 0, "equal": 1, "greater": 2}
    fn.argtypes = [buffer, ctypes.c_size_t, buffer, ctypes.c_size_t, word, ctypes.POINTER(word)]
    data = (byte * 6)(1, 2, 3, 4, 5, 6)
    dest = (byte * 6)()
    if not fn(data, len(data), dest, len(dest), 24, ctypes.byref(out)):
        raise ValueError(f"{cc} wav_swap_pcm refused a complete pair of 24-bit samples")
    if bytes(dest) != b"\x03\x02\x01\x06\x05\x04" or out.value != len(data):
        raise ValueError(f"{cc} wav_swap_pcm returned {out.value} and {list(dest)}")
    if fn(data, len(data), dest, 5, 24, ctypes.byref(out)):
        raise ValueError(f"{cc} wav_swap_pcm admitted a short destination")
    return {"swapped_bytes": len(data), "short_destination_refused": True}


def compile_samples(args, core, unit, proc, collect, text_bytes):
    rows = []
    for compiler in (args.downstream_cc or ["clang-18", "gcc-13"]):
        tag = Path(compiler).name
        obj = unit.with_name(f"{unit.stem}-{tag}.o")
        flags = ["-std=c11", "-O3", "-fPIC"]
        if platform.machine() in ("x86_64", "AMD64"):
            flags.append("-march=x86-64-v3")
        flags.extend(args.downstream_cflag)
        command = [compiler, *flags, "-I", core / "runtime", "-c", unit, "-o", obj]
        samples = [collect(command, core, unit.with_name(f"{unit.stem}-{tag}.stdout"), not args.check)
                   for _ in range(1 if args.check else args.repeats)]
        rows.append({"compiler": subprocess.check_output([compiler, "--version"], text=True).splitlines()[0],
                     "flags": flags, "samples": samples, "object_file_bytes": obj.stat().st_size,
                     "object_text_bytes": text_bytes(obj), "execution": check_library(compiler, obj, proc)})
    return rows
