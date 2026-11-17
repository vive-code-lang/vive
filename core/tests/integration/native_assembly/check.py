"""Exercise instruction selection, typed operands, authority and both exits."""
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
ISSUER = CORE / ".lake/build/bin/nativeC"
SOURCE = HERE / "main.vive"


def check():
    reference = subprocess.check_output([ISSUER, "reference", SOURCE, "main"])
    assert json.loads(reference) == {"status": "ok", "result": 99}
    for flags in ([], ["--trust-foreign-module", SOURCE]):
        refused = subprocess.run([ISSUER, SOURCE, *flags], capture_output=True)
        assert refused.returncode and b"--trust-asm-module" in refused.stderr
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        generated = subprocess.check_output([ISSUER, SOURCE, "--trust-asm-module", SOURCE])
        for flags, answer in (([], 0x0807060504030201 if platform.machine().lower() in
                               {"arm64", "aarch64", "amd64", "x86_64"} else 99), (["-DVIVE_DISABLE_ASM"], 99)):
            exe = tmp / "reverse"
            subprocess.run([os.environ.get("CC", "clang"), "-O2", "-std=c11", "-I", CORE / "runtime",
                            *flags, "-x", "c", "-", "-o", exe], input=generated, check=True)
            assert int(subprocess.check_output([exe])) == answer
        conversion = CORE / "std/native/float_to_int.vive"
        subprocess.run([ISSUER, "export-many", HERE / "conversions.vive", tmp,
                        "convert", "vive_convert", "convert_pair", "vive_convert_pair",
                        "--trust-foreign-module", conversion, "--trust-asm-module", conversion], check=True)
        for flags in ([], ["-DVIVE_DISABLE_ASM"]):
            exe = tmp / "conversions"
            subprocess.run([os.environ.get("CC", "clang"), "-O2", "-std=c11", "-I", CORE / "runtime",
                            *flags, tmp / "vive_convert.c", tmp / "vive_convert_pair.c",
                            HERE / "conversions.c", "-lm", "-o", exe], check=True)
            subprocess.run([exe], check=True)
        bad = tmp / "bad.vive"
        bad.write_text(SOURCE.read_text().replace("bswapq %[y]", "bswapq %[absent]"))
        refused = subprocess.run([ISSUER, bad, "--trust-asm-module", bad], capture_output=True)
        assert refused.returncode and b"unknown assembly operand 'absent'" in refused.stderr
    print("Typed assembly, scoped grant, native execution and portable refusal passed.")


if __name__ == "__main__":
    check()
