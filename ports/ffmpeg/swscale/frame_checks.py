"""Compare complete AVFrame buffers and public scaler return codes."""
from contextlib import ExitStack
import struct
import subprocess


def visible_pixels(data):
    size, = struct.unpack_from("=Q", data, 8)
    return data[16:16 + size]


def record(process, case, *, byte_order="="):
    process.stdin.write((" ".join(map(str, case)) + "\n").encode())
    process.stdin.flush()
    prefix = process.stdout.read(8)
    if len(prefix) != 8:
        raise RuntimeError(f"{process.args} exited {process.poll()} on {case}")
    size, = struct.unpack(byte_order + "Q", prefix)
    data = process.stdout.read(size)
    if len(data) != size:
        raise ValueError(f"{process.args} returned a short frame on {case}")
    return data


def matching_frames(stock, vive, cases, *, accepts_refusal=None, inputs=None):
    for cpu in ("0", "1"):
        with ExitStack() as stack:
            pair = [stack.enter_context(subprocess.Popen([exe, cpu], stdin=subprocess.PIPE, stdout=subprocess.PIPE))
                    for exe in (stock, vive)]
            try:
                for case in cases():
                    requests = inputs(case) if inputs else (case, case)
                    a, b = (record(proc, entry) for proc, entry in zip(pair, requests))
                    if a != b:
                        off = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                        raise ValueError(f"{case}, CPU dispatch {cpu}, offset {off}, stock {a[off:off+4]!r}, Vive {b[off:off+4]!r}")
                    if min(struct.unpack_from("=ii", a)) < 0 and not (accepts_refusal and accepts_refusal(case)):
                        raise ValueError(f"stock and Vive refused {case} with {struct.unpack_from('=ii', a)}")
                    yield cpu, case, a
            finally:
                for proc in pair:
                    proc.stdin.close()
            for proc in pair:
                if proc.wait():
                    raise RuntimeError(f"{proc.args} exited {proc.returncode}")
