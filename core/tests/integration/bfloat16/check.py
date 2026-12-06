"""Check BF16 rows. Use --exhaustive for all binary32 inputs."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]

with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    subprocess.run([CORE / ".lake/build/bin/nativeC", "export-many",
                    CORE / "std/bfloat16.vive", work, "widen_bits_row", "vive_widen",
                    "widen_canonical_row", "vive_canon",
                    "narrow", "vive_narrow_word",
                    "narrow_row", "vive_narrow",
                    "narrow_flush", "vive_flush_word",
                    "narrow_flush_row", "vive_flush",
                    "narrow_finite_row", "vive_finite"], check=True)
    provider = CORE / "std/native/bfloat16_rows.vive"
    (work/"native.c").write_bytes(subprocess.check_output([
        CORE / ".lake/build/bin/nativeC", "export", provider, "native_f32_to_bf16_flush_row",
        "vive_native_flush", "--trust-asm-module", provider]))
    subprocess.run([os.environ.get("CC", "clang"), "-O3", "-std=c11", "-I", CORE / "runtime",
                    *work.glob("*.c"), HERE / "rows.c",
                    "-o", work / "rows"], check=True)
    subprocess.run([work / "rows", *sys.argv[1:]], check=True)
