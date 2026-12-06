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
                    "widen_flush_row", "vive_widen_flush",
                    "narrow", "vive_narrow_word",
                    "narrow_row", "vive_narrow",
                    "narrow_flush", "vive_flush_word",
                    "narrow_flush_row", "vive_flush",
                    "narrow_finite_row", "vive_finite"], check=True)
    native = CORE / "std/native/bfloat16_rows.vive"
    (work / "native.c").write_bytes(subprocess.check_output([
        CORE / ".lake/build/bin/nativeC", "export", native, "native_f32_to_bf16_flush_row",
        "vive_native_flush", "--trust-asm-module", native]))
    for provider in [CORE / "std/bfloat16_rows.vive", native]:
        layouts = work / provider.parent.name
        grants = ["--trust-asm-module", native] if provider == native else []
        subprocess.run([CORE / ".lake/build/bin/nativeC", "export-many", provider, layouts,
                        "f32_to_bf16_flush_words", "vive_box",
                        "f32_to_bf16_flush_words_inplace", "vive_box_inplace",
                        "bf16_to_f32_flush_words", "vive_select",
                        "bf16_to_f32_flush_words_inplace", "vive_select_inplace",
                        "f32_to_bf16_flush_pairs", "vive_join",
                        "bf16_pairs_to_f32_flush_rows", "vive_split", *grants], check=True)
        subprocess.run([os.environ.get("CC", "clang"), "-O3", "-std=c11", "-I", CORE / "runtime",
                        *work.glob("*.c"), *layouts.glob("*.c"), HERE / "rows.c",
                        "-o", work / "rows"], check=True)
        extra = sys.argv[1:] if provider == native else []
        subprocess.run([work / "rows", *extra], check=True)
