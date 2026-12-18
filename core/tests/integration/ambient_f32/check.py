"""Compare the native operations with the host's floating environment."""
from pathlib import Path
import json
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def check_worker_scope(work):
    source = work / "add.vive"
    operation = "pub fn add [checked ambient] (x y:f32):f32 => x + y\n"
    source.write_text(operation)
    tools = CORE / ".lake/build/bin"
    printed = subprocess.check_output([tools / "surfaceCompiler", "emit-core-export", source,
                                       "--entry", "add"], text=True)
    name = next(row.split()[2] for row in printed.splitlines() if row.startswith("ambient fn "))
    call = f"pub proc caller in x:f32 y:f32 out?:f32 ok = out err =\n  call {name} x y out ?\n  return ok\nend\n"
    source.write_text(operation + call)
    denied = subprocess.run([tools / "vive", "check", source], text=True, capture_output=True)
    assert denied.returncode == 1 and f"unknown procedure '{name}'" in denied.stderr, denied.stderr
    source.write_text(operation + call + f"pub fn {name}(x y:f32):f32 => x\n")
    result = subprocess.check_output([tools / "vive", "run", source, "caller", "1", "2"])
    assert json.loads(result) == {"status": "ok", "result": 0x3f800000}


def main():
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        check_worker_scope(work)
        sources = []
        binary = Path(work) / "probe"
        subprocess.run([CORE / ".lake/build/bin/nativeC", "bind-rust", HERE / "rows.vive",
                        work, "after_projection", "vive_after_projection"], check=True)
        for name, root, grants in (
            ("operations", "evaluate", [CORE / "std/ambient_f32.vive"]),
            *(("rows", "row_" + op, [CORE / "std/ambient_f32.vive"]) for op in ("add", "sub", "mul", "div", "magnitude", "reciprocal", "chain", "shift", "cells", "sums", "nested_sums")),
            *(("rows", root, [CORE / "std/ambient_f32.vive", HERE / "rows.vive"])
              for root in ("compare_constants", "repeated_invalid", "exact_cancellation", "row_called_magnitude")),
            *(("half", root, [HERE / "half.vive"]) for root in ("half_bits", "refused_widen", "refused_narrow")),
            ("wide", "evaluate64", [CORE / "std/ambient_f32.vive", CORE / "std/ambient_f64.vive", HERE / "wide.vive"]),
            ("wide", "row_ratio", [CORE / "std/ambient_f64.vive"]),
            ("wide", "row_choice", [CORE / "std/ambient_f32.vive", CORE / "std/ambient_f64.vive"]),
            ("wide", "row_filtered", []),
            ("wide", "row_discarded", []),
            ("wide", "row_cost", [CORE / "std/ambient_f64.vive"]),
            ("wide", "row_cell_cast", [CORE / "std/ambient_f64.vive"]),
            ("wide", "row_word_cast", [CORE / "std/ambient_f64.vive"]),
            ("wide", "row_quotient", [CORE / "std/ambient_f64.vive"]),
            ("wide", "row_signed_quotient", [CORE / "std/ambient_f64.vive", HERE / "wide.vive"]),
            ("wide", "row_digit_pair", [CORE / "std/ambient_f64.vive", HERE / "wide.vive"]),
            ("wide", "row_trial", [CORE / "std/ambient_f64.vive", HERE / "wide.vive"]),
            ("wide", "row_wide_cast", [HERE / "wide.vive"]),
            ("wide", "row_signed_cast", [CORE / "std/ambient_f64.vive"]),
            ("wide", "row_signed_shifted", [CORE / "std/ambient_f64.vive"]),
            ("wide", "row_mixed_cast", [CORE / "std/ambient_f64.vive"]),
            ("wide", "row_quotient_shifted", [CORE / "std/ambient_f64.vive"]),
            ("wide", "row_integer", [CORE / "std/ambient_f64.vive"]),
            *(("wide", "row_" + rep, [CORE / "std/ambient_f32.vive", CORE / "std/ambient_f64.vive"])
              for rep in ("i32", "u32")),
        ):
            source = work / (root + ".c")
            with source.open("wb") as output:
                subprocess.run([CORE / ".lake/build/bin/nativeC", "export", HERE / (name + ".vive"),
                                root, "vive_" + root, *(v for g in grants for v in ("--trust-foreign-module", g))],
                               stdout=output, check=True)
            sources.append(source)
        cc = [os.environ.get("CC", "clang"), "-std=c11", "-I", work, "-I", CORE / "runtime"]
        drivers = [HERE / "probe.c", HERE / "wide.c", HERE / "half.c", CORE / "bench/ieee/binary_rows.c"]
        # Keep the oracle sensitive to rounding when the workers use package release flags.
        subprocess.run([*cc, "-O3", "-frounding-math", "-c", *drivers], cwd=work, check=True)
        objects = [work / (driver.stem + ".o") for driver in drivers]
        for flags, oracle in (
            (["-O2", "-frounding-math"], drivers),
            (["-O3", "-frounding-math", "-ffp-contract=off"], drivers),
            (["-O3", "-fPIC"], objects),
        ):
            subprocess.run([*cc, *flags, *sources, *oracle, "-lm", "-o", binary], check=True)
            subprocess.run([binary], check=True)
        policy = HERE / "policy.vive"
        targets = ("policy", "strict_sum")
        policy_sources = [work / f"{target}.c" for target in targets]
        for target, source in zip(targets, policy_sources):
            with source.open("wb") as output:
                subprocess.run([CORE / ".lake/build/bin/nativeC", "export", policy, target, "vive_" + target,
                                "--trust-foreign-module", policy], stdout=output, check=True)
        cc = [os.environ.get("CC", "clang"), "-std=c11", "-O3"]
        driver = work / "driver.o"
        strict = work / "strict.o"
        subprocess.run([*cc, "-frounding-math", "-c", HERE / "policy.c", "-o", driver], check=True)
        subprocess.run([*cc, "-frounding-math", "-DSTRICT_REFERENCE", "-c", HERE / "policy.c",
                        "-o", strict], check=True)
        for flags in ([], ["-fno-signed-zeros", "-fno-math-errno"]):
            subprocess.run([*cc, *flags, "-DREFERENCE", "-I", CORE / "runtime",
                            *policy_sources, HERE / "policy.c", driver, strict, "-lm", "-o", binary], check=True)
            subprocess.run([binary], check=True)
        with (work / "checked.h").open("wb") as output:
            subprocess.run([CORE / ".lake/build/bin/nativeC", "export-local", policy, "policy", "vive_policy",
                            "--trust-foreign-module", policy], stdout=output, check=True)
        subprocess.run([*cc, "-I", work, "-I", CORE / "runtime", HERE / "embed.c", "-lm", "-o", binary], check=True)
        subprocess.run([binary], check=True)
        conflict = work / "conflict.vive"
        conflict.write_text("places: word\nambient fn mixed = f64.native_expr x0 + from_u64(x0)\n"
                            "pub fn entry(raw) -> out => raw\n")
        checked = subprocess.run([CORE / ".lake/build/bin/vive", "check", conflict],
                                 capture_output=True, text=True)
        assert checked.returncode == 1 and "x0 has conflicting scalar types" in checked.stderr


if __name__ == "__main__":
    main()
