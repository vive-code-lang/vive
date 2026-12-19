"""Compare portable and accelerated SHA compression and stream updates, including mutations on refusal."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import ctypes as ct
import hashlib
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import ByteView, observe_calls


def blocks(family):
    sizes = {
        "sha1": [0, 1, 16, 20, 27, 28, 63, 91, 92, 93, 127, 257],
        "sha256": [0, 1, 16, 31, 32, 63, 95, 103, 104, 105, 127, 257],
        "sha512": [63, 199, 200, 201],
    }
    for seed in (0, 71):
        for size in sizes[family]:
            yield (bytes((seed + 17 * i) % 256 for i in range(size)),)

    # Initialize the FIPS 180-4 chaining words and pad the message "abc".
    iv = {
        "sha1": "67452301efcdab8998badcfe10325476c3d2e1f0",
        "sha256": "6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19",
        "sha512": ("6a09e667f3bcc908bb67ae8584caa73b3c6ef372fe94f82ba54ff53a5f1d36f1"
                   "510e527fade682d19b05688c2b3e6c1f1f83d9abfb41bd6b5be0cd19137e2179"),
    }
    block = b"abc\x80" + bytes(hashlib.new(family).block_size - 5) + b"\x18"
    yield (bytes.fromhex(iv[family]) + (3).to_bytes(8, "big") + block,)


def sha1_schedule_tail(block):
    words = list(struct.unpack(">16I", block))
    for _ in range(64):
        value = words[-3] ^ words[-8] ^ words[-14] ^ words[-16]
        words.append(((value << 1) | (value >> 31)) & 0xffffffff)
    return struct.pack(">16I", *words[-16:])


def updates():
    for size, count, length in [
        (103, 0, 128), (104, 0, 63), (104, 0, 64), (104, 0, 128),
        (105, 0, 193), (137, 13, 193), (104, 63, 129),
        (104, (1 << 61) - 2, 1), (104, (1 << 61) - 1, 1), (104, (1 << 64) - 1, 1),
    ]:
        context = bytearray((17 * i + 23) % 256 for i in range(size))
        context[32:40] = count.to_bytes(8, "big")
        yield bytes(context), bytes((29 * i + 7) % 256 for i in range(length))


def reference(file, worker, frames):
    calls = ((worker, ["hex:" + arg.hex() for arg in args]) for args in frames)
    rows = observe_calls(file, calls, CORE)
    expected = []
    for row in rows:
        output, = row["mutableBytes"]
        expected.append((row["status"], bytes(output)))
    return tuple(expected)


def check_native(unit, symbol, frames, expected, cc, opt):
    image = unit.with_name(unit.stem + opt + ".so")
    subprocess.run([cc, opt, "-std=c11", "-shared", "-fPIC", "-I", CORE / "runtime", unit, "-o", image], check=True)
    invoke = getattr(ct.CDLL(str(image)), symbol)
    # The writable context and optional read-only input have different alignment and guard bytes.
    pads = [(b"\xa7" * 9, b"\xa7" * 8), (b"\x61" * 5, b"\x61" * 7)]
    invoke.argtypes = [ct.c_void_p, ct.c_size_t] * len(frames[0])
    invoke.restype = ct.c_bool
    for index, (args, (status, output)) in enumerate(zip(frames, expected, strict=True)):
        case = f"{unit.stem} {opt} frame {index}"
        views = [ByteView(data, *pad) for data, pad in zip(args, pads)]
        ok = invoke(*(arg for view in views for arg in view.args))
        assert status == ("ok" if ok else "err"), case
        for i, (view, after) in enumerate(zip(views, (output, *args[1:]))):
            view.check(after, f"{case} view {i}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default=os.getenv("CC", "clang"))
    args = parser.parse_args()
    compiler = args.native_c.resolve()
    with tempfile.TemporaryDirectory(prefix="vive-sha-frames-") as name, ThreadPoolExecutor() as pool:
        jobs = []

        def schedule(file, worker, frames, *options):
            # Both readers finish before the next edit to sha_stream.vive.
            # Each C build sees only its own unit and recorded expectations.
            expected = reference(file, worker, frames)
            unit = file.with_suffix(".c")
            symbol = "vive_" + worker
            with unit.open("w") as output:
                subprocess.run([compiler, "export", file, worker, symbol, *options], cwd=CORE, stdout=output, check=True)
            for opt in ("-O2", "-Os"):
                jobs.append(pool.submit(check_native, unit, symbol, frames, expected, args.cc, opt))
            return expected

        root = Path(name)
        directory = root / HERE.relative_to(CORE)
        directory.mkdir(parents=True)
        stream = root / "std/sha_stream.vive"
        stream.parent.mkdir()
        shutil.copy(CORE / "std/sha_stream.vive", stream)
        source = (HERE / "contexts.vive").read_text()
        for family, resident in (("sha1", "sha1_try_resident"), ("sha256", "sha256_resident"),
                                 ("sha512", None)):
            frames = list(blocks(family))
            file = directory / (family + ".vive")
            header = "\npub proc run_block in data:mutbytes ok = err =\n"
            portable = f"  call {family}_compress_portable data ?\n  return ok\nend\n"
            file.write_text(source + header + portable)
            expected = schedule(file, "run_block", frames)
            if family == "sha1":
                for (before,), (status, after) in zip(frames, expected, strict=True):
                    if len(before) < 92:
                        assert status == "err" and after == before
                    else:
                        assert status == "ok" and after[28:92] == sha1_schedule_tail(before[28:92])
            status, context = expected[-1]
            assert status == "ok" and context.startswith(hashlib.new(family, b"abc").digest())
            if resident is None:
                continue
            file = directory / (family + "_accelerated.vive")
            file.write_text(f"import std.native.{family} as isa\n" + source + header +
                            f"  call isa.{resident} data -> done portable\ndone: return ok\nportable:\n" + portable)
            provider = CORE / "std/native" / (family + ".vive")
            accelerated = schedule(file, "run_block", frames, "--trust-asm-module", provider)
            assert accelerated == expected

        template = stream.read_text()
        reset = "      used = 0\n"
        frames = list(updates())
        traces = []
        for variant, body in (
            ("stream", template),
            ("shifted-reset", template.replace(reset, "      used = 1\n", 1)),
            ("observable-write", template.replace(reset, reset + "      context.u32be[@countAt] = 235\n", 1)),
        ):
            stream.write_text(body)
            file = directory / (variant + ".vive")
            file.write_text(source)
            traces.append(schedule(file, "sha256_update", frames))
        for job in jobs:
            job.result()
        for (context, chunk), (status, updated) in zip(frames, traces[0], strict=True):
            total = int.from_bytes(context[32:40], "big") + len(chunk)
            if len(context) < 104 or total >= 1 << 61:
                assert (status, updated) == ("err", context)
            else:
                assert status == "ok" and int.from_bytes(updated[32:40], "big") == total
        if len(set(traces)) != 3:
            raise ValueError("the stream controls must produce distinct observed frame states")
    print("SHA-1, SHA-256 and SHA-512 matched hashlib and all reference frames at -O2 and -Os.")
    print("Three stream variants matched the reference on normal and refused updates.")


if __name__ == "__main__":
    main()
