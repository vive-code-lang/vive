"""Replay ordinary fork admission, conditional release, and the private two-bit adapter on Linux."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def output(*args):
    return subprocess.check_output(args, text=True)


def source_cases(bins, temp):
    source = (HERE / "settle.vive").read_text()
    dependent = source.replace("ok accepted:word", "ok handle:owner accepted:word")
    dependent = dependent.replace("committed:\n  release handle", "committed:")
    path = temp / "fork.vive"
    path.write_text(dependent)
    bad = subprocess.run([bins / "vive", "check", path], capture_output=True, text=True)
    assert bad.returncode == 1 and "disagree on its input type" in bad.stderr, bad.stderr
    for left in (0, 1):
        for right in (0, 1):
            path.write_text(source.replace("set x 0", f"set x {left}").replace("set y 1", f"set y {right}"))
            reference = json.loads(output(bins / "nativeC", "reference", path, "--observe"))
            assert reference["status"] == ("ok" if left and right else "err")
            owners = [(row["bank"], row["receipts"]) for row in reference["rows"] if row["next"]]
            assert owners == [(0, [0]), (2, [0])]
            generated = temp / "generated.c"
            generated.write_text(output(bins / "nativeC", "--observe", path))
            for cc in ("gcc-13", "clang-18"):
                obj, exe = temp / "generated.o", temp / "generated"
                flags = [cc, "-std=c11", "-O2", "-pthread", "-DVIVE_OBSERVE=1", "-I", CORE / "runtime"]
                subprocess.run([*flags, "-c", generated, "-o", obj], check=True)
                assert "vive_fork" in output("nm", "-u", obj).split()
                subprocess.run([*flags, obj, CORE / "runtime/runtime.c", "-o", exe], check=True)
                assert json.loads(output(exe)) == reference
    print("4 reference and 8 generated pthread executions released both owners; ambiguous continuation rejected.")


def wrapper_sizes(temp):
    print("compiler opt result text_bytes")
    for cc in ("gcc-13", "clang-18"):
        for opt in ("-O3", "-Os"):
            flags = [cc, "-std=c11", opt, "-march=x86-64-v3", "-fPIC", "-ffunction-sections", "-I", CORE / "runtime"]
            for mode, definition in (("pair", []), ("and", ["-DCOLLAPSE"]), ("eager-and", ["-DEAGER"])):
                obj, exe = temp / "status.o", temp / "observe"
                subprocess.run([*flags, *definition, "-c", HERE / "status.c", "-o", obj], check=True)
                rows = [s.split() for s in output("nm", "-S", "--defined-only", obj).splitlines()]
                size = sum(int(row[1], 16) for row in rows if len(row) == 4 and row[2].lower() == "t")
                print(cc, opt, mode, size)
                for fallback in [False, True] if mode == "pair" else [False]:
                    inject = ["-DFORCE_FALLBACK", "-Wl,--wrap=pthread_create"] if fallback else []
                    subprocess.run([*flags, *inject, "-pthread", HERE / "observe.c", obj,
                                    CORE / "runtime/runtime.c", "-o", exe], check=True)
                    observed = subprocess.run([exe], cwd=temp, capture_output=True, text=True)
                    if mode == "pair":
                        observed.check_returncode()
                    else:
                        assert observed.returncode != 0 and "status == 2 * l + r" in observed.stderr, observed.stderr


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    bins = parser.parse_args().bin_dir.resolve()
    with tempfile.TemporaryDirectory(prefix="vive-fork-outcomes-") as directory:
        temp = Path(directory)
        source_cases(bins, temp)
        wrapper_sizes(temp)
