"""Compare independently admitted native exports with a shared source check."""

import argparse
import ctypes
from pathlib import Path
import subprocess
import tempfile


CORE = Path(__file__).resolve().parents[2]


def compare(compiler, source, names, out, *grants):
    pairs = [(name, "vive_" + name) for name in names]
    flags = [arg for grant in grants for arg in ("--trust-foreign-module", grant)]
    subprocess.run([compiler, "export-many", source, out,
                    *(arg for pair in pairs for arg in pair), *flags], check=True)
    for name, symbol in pairs:
        single = subprocess.check_output([compiler, "export", source, name, symbol, *flags])
        assert (out / (symbol + ".c")).read_bytes() == single, name


def rejected(compiler, source, pairs, out, *flags, first_error=None):
    proc, symbol = first_error or pairs[-2:]
    single = subprocess.run([compiler, "export", source, proc, symbol, *flags], capture_output=True)
    batch = subprocess.run([compiler, "export-many", source, out, *pairs, *flags], capture_output=True)
    assert single.returncode == batch.returncode == 1 and batch.stderr == single.stderr, batch
    assert not out.exists(), out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=CORE / ".lake/build/bin/nativeC")
    args = parser.parse_args()
    compiler = args.compiler.resolve()
    system = CORE / "bench/native/export-buffer.vive"
    media = CORE.parent / "ports/ffmpeg/g711.vive"
    resources = CORE / "examples/resource"
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        compare(compiler, media, ["decode_alaw", "encode_mulaw", "decode_mulaw", "encode_alaw"], work / "audio")
        compare(compiler, system, ["bump_first"], work / "system")
        lib = work / "system.so"
        subprocess.run(["cc", "-std=c11", "-O2", "-shared", "-fPIC", "-pthread",
                        "-I", CORE / "runtime", work / "system/vive_bump_first.c",
                        CORE / "runtime/runtime.c", "-o", lib], check=True)
        bump = ctypes.CDLL(str(lib)).vive_bump_first
        word = ctypes.c_uint64
        bump.argtypes = [ctypes.POINTER(word), ctypes.c_size_t, ctypes.POINTER(word)]
        bump.restype = ctypes.c_bool
        inp, result = word(41), word(123)
        assert bump(ctypes.byref(inp), 1, ctypes.byref(result)) and result.value == 42 and inp.value == 41
        assert not bump(None, 0, ctypes.byref(result)) and result.value == 42
        rejected(compiler, system, ["bump_first", "vive_first", "extra_owner", "vive_extra"], work / "bad-abi")
        failures = ["extra_owner", "vive_extra", "absent_proc", "vive_absent"]
        rejected(compiler, system, failures, work / "two-errors", first_error=failures[:2])
        collision = work / "colliding"
        refused = subprocess.run([compiler, "export-many", system, collision,
                                  "bump_first", "vive_probe", "bump_first", "vive_Probe"], capture_output=True)
        assert refused.returncode == 2 and not collision.exists(), refused

        clients = Path(__file__).with_name("clients.vive")
        cursor, worker = resources / "cursor.vive", resources / "pending-read.vive"
        compare(compiler, clients, ["walk_pair", "read_jobs"], work / "foreign", cursor, worker)
        rejected(compiler, clients, ["walk_pair", "vive_cursor", "read_jobs", "vive_jobs"],
                 work / "missing-grant", "--trust-foreign-module", cursor)
    print("Single and batch C match. System ABI outcomes, error diagnostics and per-entry grants passed.")


if __name__ == "__main__":
    main()
