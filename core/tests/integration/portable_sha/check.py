"""Compare portable SHA block and stream updates with checked reference execution, including partial mutations on refusal."""
import argparse
import ctypes
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
PORT = CORE.parent / "ports/defradb"


def native_entries(tmp, file, worker, compiler, cc):
    symbol = "vive_" + worker
    unit = file.with_suffix(".c")
    with unit.open("w") as output:
        subprocess.run([compiler, "export", file, worker, symbol], cwd=CORE, stdout=output, check=True)
    for opt in ("-O2", "-Os"):
        image = tmp / (file.stem + opt + ".so")
        subprocess.run([cc, opt, "-std=c11", "-shared", "-fPIC", "-I", CORE / "runtime", unit, "-o", image], check=True)
        yield opt, getattr(ctypes.CDLL(str(image)), symbol)


def check_variant(tmp, name, source, worker, compiler, cc, family):
    file = tmp / (name + ".vive")
    source += f"\nproc run_block in data:mutbytes ok = err =\n  call {worker} data ?\n  return ok\nend\n"
    file.write_text(source)
    reference = subprocess.check_output(
        ["lake", "env", "lean", "--run", HERE / "Reference.lean", file, family], cwd=CORE, text=True
    ).splitlines()
    for opt, invoke in native_entries(tmp, file, "run_block", compiler, cc):
        invoke.argtypes = [ctypes.c_void_p, ctypes.c_size_t]
        invoke.restype = ctypes.c_bool
        for row in reference:
            seed, count, ok, result = row.split(" ", 3)
            size = int(count)
            before = bytes((int(seed) + 17*i) % 256 for i in range(size))
            data = bytearray(b"\xa7" * 9 + before + b"\xa7" * 8)
            buf = (ctypes.c_ubyte * len(data)).from_buffer(data)
            observed = invoke(ctypes.byref(buf, 9), size)
            after = bytes(map(int, result.split(","))) if result else b""
            assert observed == (ok == "true") and data == b"\xa7"*9 + after + b"\xa7"*8, (name, opt, seed, size)


def check_stream(tmp, name, source, compiler, cc):
    file = tmp / (name + ".vive")
    file.write_text(source)
    worker = "sha256_update"
    rows = subprocess.check_output(
        ["lake", "env", "lean", "--run", HERE / "StreamReference.lean", file, worker], cwd=CORE, text=True
    ).splitlines()
    for opt, invoke in native_entries(tmp, file, worker, compiler, cc):
        invoke.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t]
        invoke.restype = ctypes.c_bool
        for row in rows:
            size, count, length, ok, output = row.split(" ")
            size, count, length = map(int, (size, count, length))
            initial = bytearray((17*i + 23) % 256 for i in range(size))
            initial[32:40] = count.to_bytes(8, "big")
            input_bytes = bytes((29*i + 7) % 256 for i in range(length))
            data = bytearray(b"\xa7"*9 + initial + b"\xa7"*8)
            inputs = bytearray(b"\x61"*5 + input_bytes + b"\x61"*7)
            dst = (ctypes.c_ubyte * len(data)).from_buffer(data)
            src = (ctypes.c_ubyte * len(inputs)).from_buffer(inputs)
            result = invoke(ctypes.byref(dst, 9), size, ctypes.byref(src, 5), length)
            expected = bytes(map(int, output.split(",")))
            assert result == (ok == "true") and data == b"\xa7"*9 + expected + b"\xa7"*8, (name, opt, row)
            assert inputs == b"\x61"*5 + input_bytes + b"\x61"*7
    return tuple(rows)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-sha-frames-") as name:
        root = Path(name)
        (root / "core").mkdir()
        (root / "core/std").symlink_to(CORE / "std", target_is_directory=True)
        port = root / "ports/defradb"
        for family in ("sha1", "sha256"):
            directory = port / family
            directory.mkdir(parents=True)
            source = (PORT / family / "rounds.vive").read_text()
            (directory / "rounds.vive").write_text(source)
            check_variant(directory, family, source, family + "_compress_portable",
                          args.native_c.resolve(), args.cc, family)

        directory = port / "sha256"
        family = (CORE / "std/sha_stream.vive").read_text()
        stream = (PORT / "sha256/sha256.vive").read_text()
        shutil.copyfile(PORT / "sha256/block.vive", directory / "block.vive")
        # Point the isolated caller at the stream variant under test.
        stream = stream.replace("../../../core/std/sha_stream.vive", "../sha_stream.vive")
        reset = "    pos = blockAt\n"
        traces = []
        for variant, body in (
            ("stream", family),
            ("shifted-reset", family.replace(reset, "    pos = blockAt + 1\n", 1)),
            ("observable-write", family.replace(reset, reset + "    context.u32be[countAt] = 235\n", 1)),
        ):
            (port / "sha_stream.vive").write_text(body.replace("import byte_copy.vive", "import ../../core/std/byte_copy.vive"))
            traces.append(check_stream(directory, variant, stream, args.native_c.resolve(), args.cc))
        if len(set(traces)) != 3:
            raise ValueError("the stream controls must produce distinct observed frame states")
    print("Both portable compressions matched all 48 reference frames at -O2 and -Os.")
    print("Three stream variants matched the reference on normal and refused updates.")


if __name__ == "__main__":
    main()
