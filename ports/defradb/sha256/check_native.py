"""Compare every byte of the portable and native streaming states."""
import argparse
import ctypes as ct
import hashlib
import os
from pathlib import Path
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2] / "core"


def check_stream(compiler, cc, directory, algorithm, digest_size, frame_size):
    folder = HERE.parent / algorithm
    root = folder / (algorithm + ".vive")
    selected = folder / "native_block.vive"
    assembly = folder / "instructions.vive" if algorithm == "sha256" else selected
    operations = ["start", "update", "final"]
    sources = []
    for profile, flags in (("vive_checked", []), ("vive_selected", ["--use-module", folder / "block.vive", selected,
                                                          "--trust-asm-module", assembly])):
        entries = [v for op in operations for v in (f"{algorithm}_{op}", f"{profile}_{op}")]
        subprocess.run([compiler, "export-many", root, directory, *entries, *flags], check=True)
        sources.extend(directory / f"{profile}_{op}.c" for op in operations)

    profiles = ["vive_checked", "vive_selected"]
    if algorithm == "sha256":
        # The explicit streaming API is also consumed by existing port clients.
        names = ["update", "final"]
        entries = [v for op in names for v in (f"sha256_{op}_native", f"vive_explicit_{op}")]
        subprocess.run([compiler, "export-many", folder / "native.vive", directory, *entries,
                        "--trust-asm-module", assembly], check=True)
        sources.extend(directory / f"vive_explicit_{op}.c" for op in names)
        profiles.append("vive_explicit")

    for name, flags in (("native", []), ("fallback", ["-DVIVE_DISABLE_ASM"])):
        so = directory / f"{name}.so"
        subprocess.run([cc, "-O3", "-std=c11", "-shared", "-fPIC", "-I", CORE / "runtime",
                        *flags, *sources, "-o", so], check=True)
        lib = ct.CDLL(str(so))
        rng = random.Random(739)
        for profile in profiles:
            for op in operations:
                if profile == "vive_explicit" and op == "start":
                    continue
                f = getattr(lib, f"{profile}_{op}")
                f.argtypes = [ct.c_void_p, ct.c_size_t] * (1 if op == "start" else 2)
                f.restype = ct.c_bool
        for chunks in ([0], [1, 54], [56], [63, 1], [64, 64], [65, 192, 77], [334], [11, 1024, 2, 512]):
            frames = {profile: ct.create_string_buffer(frame_size) for profile in profiles}
            for profile, frame in frames.items():
                start = lib.vive_selected_start if profile == "vive_selected" else lib.vive_checked_start
                assert start(frame, frame_size)
            digest = hashlib.new(algorithm)
            for size in chunks:
                data = rng.randbytes(size)
                digest.update(data)
                for profile, frame in frames.items():
                    assert getattr(lib, profile+"_update")(frame, frame_size, data, size)
                    assert frame.raw == frames["vive_checked"].raw
            for profile, frame in frames.items():
                output = ct.create_string_buffer(digest_size)
                assert getattr(lib, profile+"_final")(frame, frame_size, output, digest_size)
                assert output.raw == digest.digest() and frame.raw == frames["vive_checked"].raw
        for capacity, count in ((frame_size-1, 0), (frame_size, 2**61-32), (frame_size, 2**61)):
            frame = bytearray(rng.randbytes(frame_size))
            frame[digest_size:digest_size+8] = count.to_bytes(8, "big")
            for profile in profiles:
                ctx = ct.create_string_buffer(bytes(frame), frame_size)
                assert not getattr(lib, profile+"_update")(ctx, capacity, bytes(128), 128)
                assert ctx.raw == frame


def check(compiler, cc, directory):
    for name, size, frame in (("sha1", 20, 92), ("sha256", 32, 104)):
        out = directory / name
        out.mkdir()
        check_stream(compiler, cc, out, name, size, frame)
    # A native provider may have the same C name as a private compression helper.
    collision = directory / "names.vive"
    collision.write_text(f"""import {os.path.relpath(HERE / "sha256.vive", directory.resolve())}
private foreign trusted nounwind proc notify c vv_sha_read in n:word ok = err =
proc finish in ctx:mutbytes digest:mutbytes ok = err =
  locals n:word
  bytes.len n ctx
  call notify n ?
  call sha256_final ctx digest ?
  return ok
end
""")
    unit = subprocess.check_output([compiler, "export-local", collision, "finish", "vive_first",
                                    "finish", "vive_second", "--trust-foreign-module", collision])
    subprocess.run([cc, "-O3", "-std=c11", "-I", CORE / "runtime", "-x", "c", "-c", "-",
                    "-o", directory / "names.o"], input=unit, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=CORE/".lake/build/bin/nativeC")
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(args.compiler, args.cc, Path(tmp))
    print("Native instructions and portable fallbacks matched the complete streaming state, digest and refusal frames.")
