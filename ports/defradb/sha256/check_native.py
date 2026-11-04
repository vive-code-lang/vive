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


def check(compiler, cc, directory):
    source = HERE / "native.vive"
    names = ["sha256_start", "sha256_update", "sha256_update_native", "sha256_final", "sha256_final_native"]
    subprocess.run([compiler, "export-many", source, directory, *[v for n in names for v in (n, "vive_"+n)],
                    "--trust-foreign-module", source], check=True)
    rng = random.Random(739)
    for provider in (HERE / "native.c", directory / "decline.c"):
        if provider.parent == directory:
            provider.write_text("#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n"
                                "bool vive_sha256_native_blocks(uint8_t *c, size_t n, const uint8_t *p, size_t s) "
                                "{ return false; }\n"
                                "bool vive_sha256_native_resident(uint8_t *p, size_t n) { return false; }\n")
        so = directory / (provider.stem + ".so")
        subprocess.run([cc, "-O3", "-std=c11", "-shared", "-fPIC", "-I", CORE / "runtime",
                        *[directory / ("vive_"+n+".c") for n in names], provider, "-o", so], check=True)
        lib = ct.CDLL(str(so))
        for name in names:
            f = getattr(lib, "vive_"+name)
            setattr(lib, name, f)
            f.argtypes = [ct.c_void_p, ct.c_size_t] * (1 if name == "sha256_start" else 2)
            f.restype = ct.c_bool
        for chunks in ([0], [1, 54], [56], [63, 1], [64, 64], [65, 192, 77], [334], [11, 1024, 2, 512]):
            reference = ct.create_string_buffer(104)
            native = ct.create_string_buffer(104)
            assert lib.sha256_start(reference, 104) and lib.sha256_start(native, 104)
            digest = hashlib.sha256()
            for size in chunks:
                data = rng.randbytes(size)
                digest.update(data)
                assert lib.sha256_update(reference, 104, data, size)
                assert lib.sha256_update_native(native, 104, data, size)
                assert native.raw == reference.raw
            output = ct.create_string_buffer(32)
            assert lib.sha256_final(reference, 104, output, 32) and output.raw == digest.digest()
            assert lib.sha256_final_native(native, 104, output, 32) and output.raw == digest.digest()
            assert reference.raw == native.raw
        for capacity, count in ((103, 0), (104, 2**61-32), (104, 2**61)):
            frame = bytearray(rng.randbytes(104))
            frame[32:40] = count.to_bytes(8, "big")
            ctx = ct.create_string_buffer(bytes(frame), 104)
            assert not lib.sha256_update_native(ctx, capacity, bytes(128), 128)
            assert ctx.raw == frame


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
    print("Native and declining providers matched the complete streaming state, digest and refusal frames.")
