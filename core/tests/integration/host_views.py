"""Run the same host reads through checked execution, C, Rust and the C FFI."""
import os
from pathlib import Path
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[2]
FIXTURES = CORE / "tests/integration/checked_optimizer"


def main():
    source = FIXTURES / "hosts.vive"
    binary = CORE / ".lake/build/bin"
    cc = os.environ.get("CC", "clang")
    runtime = CORE / "runtime"
    run = subprocess.run
    run(["lake", "env", "lean", "--run", FIXTURES / "HostViews.lean", source], cwd=CORE, check=True)
    with tempfile.TemporaryDirectory(prefix="vive-host-views-") as tmp:
        out = Path(tmp)
        run([binary / "nativeC", "export-many", "--rust-bindings", source, out,
             "guarded", "vive_guarded", "dynamic", "vive_dynamic", "stored", "vive_stored",
             "observe_status", "vive_observe_status", "guarded", "vive_value", "--value-root", "vive_value",
             "--value-root", "vive_observe_status"], check=True)
        rust_exports = [(source, name, out / f"{name}.rs")
                        for name in ("guarded", "dynamic", "split_status", "observe_status", "scan_status", "window_status", "equal_names")]
        run([binary / "nativeRust", "export-many", *(arg for entry in rust_exports for arg in entry)], check=True)
        objects = []
        for src in [*sorted(out.glob("*.c")), runtime / "runtime.c"]:
            obj = out / (src.stem + ".o")
            run([cc, "-std=c11", "-pthread", "-I", runtime, "-c", src, "-o", obj], check=True)
            objects.append(obj)
        run([cc, "-std=c11", "-pthread", "-I", runtime, "-I", out, FIXTURES / "host_driver.c",
             *objects, "-o", out / "c-driver"], check=True)
        run([out / "c-driver"], check=True)
        run(["rustc", "--edition=2021", "-Awarnings", FIXTURES / "host_driver.rs",
             "-C", f"link-arg={out / 'vive_value.o'}", "-C", f"link-arg={out / 'runtime.o'}",
             "-C", "link-arg=-pthread", "-o", out / "rust-driver"],
            env={**os.environ, "VIVE_TEST_EXPORTS": str(out)}, check=True)
        run([out / "rust-driver"], check=True)
        # Reusing a symbol for a scalar entry retires its generated host-layout header.
        scalar = CORE / "tests/integration/linked_calls/main.vive"
        run([binary / "nativeC", "export-many", scalar, out, "run_twice", "vive_guarded"], check=True)
        assert not (out / "vive_guarded.h").exists()
    print("Reference, native C, direct Rust and the C FFI agreed on host access and refusal.")


if __name__ == "__main__":
    main()
