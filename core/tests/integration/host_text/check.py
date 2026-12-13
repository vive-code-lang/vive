"""Check borrowed host data, Rust names and typed results."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
EXPORT = CORE / "tools/rust_host.py"


def main():
    with tempfile.TemporaryDirectory(prefix="vive-host-text-") as name:
        out = Path(name)
        bundle = out / "bundle"
        subprocess.run([CORE.parent / "vive", "emit-core-exports", HERE / "results.vive",
                        "--entry", "lookup", "--bundle", "--output-dir", bundle],
                       check=True, timeout=120, stdout=subprocess.DEVNULL)
        manifest = json.loads((bundle / "manifest.json").read_text())
        for source, procedure, driver, variable, expected in (
            ("equal.vive", "equal_pair", "driver.rs", "VIVE_TEXT_EQUALITY_MODULE",
             "4490 independent complete-byte equality histories; 8980 policy observations\n"),
            ("record.vive", "read_value", "record_driver.rs", "VIVE_TEXT_RECORD_MODULE", ""),
            ("names.vive", "difference", "names.rs", "VIVE_NAMES_MODULE", ""),
            ("results.vive", "lookup", "results.rs", "VIVE_LOOKUP_MODULE", ""),
            (bundle / manifest["core_module"], manifest["entries"][0]["core_entry"],
             "results.rs", "VIVE_LOOKUP_MODULE", ""),
            ("inputs.vive", "post", "post.rs", "VIVE_POST_MODULE", ""),
            ("inputs.vive", "select", "select.rs", "VIVE_SELECT_MODULE", ""),
            ("inputs.vive", "detail", "detail.rs", "VIVE_DETAIL_MODULE", ""),
            ("inputs.vive", "choose", "choose.rs", "VIVE_CHOOSE_MODULE", ""),
            ("inputs.vive", "rows", "rows.rs", "VIVE_ROWS_MODULE", ""),
            ("owners.vive", "first", "owners.rs", "VIVE_FIRST_MODULE", ""),
        ):
            generated = out / (procedure + ".rs")
            emitted = subprocess.run([EXPORT, "export", HERE / source, procedure],
                                     stdout=subprocess.PIPE, text=True, check=True, timeout=120)
            generated.write_text(emitted.stdout)
            binary = out / procedure
            build = [CORE / "tools/rust_host.py", "rustc", "--edition=2021",
                     "-Awarnings", "-Copt-level=2", HERE / driver, "-o", binary]
            env = {**os.environ, variable: str(generated)}
            subprocess.run(build, env=env, check=True, timeout=120)
            result = subprocess.run([binary], capture_output=True, text=True,
                                    check=True, timeout=120)
            if result.stderr or result.stdout != expected:
                raise ValueError(f"Unexpected output for {procedure}\n{result.stderr}{result.stdout!r}")
            if procedure in ("detail", "choose", "rows"):
                bad = subprocess.run([*build, "--cfg", "escape"], env=env, timeout=120,
                                     capture_output=True, text=True)
                if not bad.returncode or "E0515" not in bad.stderr:
                    raise ValueError("expected a loan of local storage to fail: " + bad.stderr)
        for source, entry, error in (("results.vive", "conceal", "public, copyable"),
                                     ("inputs.vive", "expose", "without padding"),
                                     ("inputs.vive", "mixed", "unrestricted elements"),
                                     ("owners.vive", "overwrite", "cannot lend a writable owner"),
                                     ("inputs.vive", "status", "constructible, copyable")):
            hidden = subprocess.run([CORE / ".lake/build/bin/nativeC", "bind-rust", HERE / source,
                                     out, entry, "vive_hidden"], capture_output=True, text=True)
            if not hidden.returncode or error not in hidden.stderr:
                raise ValueError(entry + " exposed a protected value: " + hidden.stderr)
    print("Generic host text policies and Rust name resolution passed.")


if __name__ == "__main__":
    main()
