"""Check cleanup permissions and the native fault/refusal paths for a hidden choice."""
import argparse
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def run(*args, **kwargs):
    result = subprocess.run(args, text=True, capture_output=True, **kwargs)
    if result.returncode:
        raise RuntimeError(f"{args[0]} exited {result.returncode}\n{result.stdout}{result.stderr}")
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--sanitizer-cc", default="clang")
    args = parser.parse_args()
    core, out = args.core.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    bins = core / ".lake/build/bin"
    env = {**os.environ, "LEAN_PATH": str(core / ".lake/build/lib/lean")}
    (out / "proof.log").write_text(run(args.lean, HERE / "Unwind.lean", env=env))

    src = HERE / "unwind.vive"
    c = run(bins / "nativeC", "export", src, "unwind_choice", "vive_unwind_choice",
            "--trust-foreign-module", HERE / "handles.vive")
    (out / "unwind_generated.c").write_text(c)
    source = src.read_text()
    for module in ("choice.vive", "handles.vive"):
        source = source.replace("import " + module, "import " + os.path.relpath(HERE / module, out))
    for label, ty in (("hidden", "Choice<HeldFile,owner>"), ("mandatory", "HeldFile")):
        invalid = out / (label + ".vive")
        invalid.write_text(source + f"""
proc unfinished in live:{ty} edge:word trace:mutbytes ok = err =
  call interrupt edge trace -> yes no
yes: return ok
no: return err
end
""")
        result = subprocess.run([bins / "vive", "check", invalid], text=True, capture_output=True)
        required = f"'{ty}' has no implicit disposer"
        if result.returncode == 0 or required not in result.stderr:
            raise RuntimeError((label, result.returncode, result.stderr))
        (out / (label + ".err")).write_text(result.stderr)

    for name, cc, flags in (
        ("normal", args.cc, []),
        ("sanitizer", args.sanitizer_cc, ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"]),
    ):
        exe = out / name
        run(cc, "-std=c11", "-O2", *flags, "-I", core / "runtime", "-I", out,
            HERE / "unwind_host.c", HERE / "provider.c", "-o", exe)
        rows = run(exe)
        (out / (name + ".txt")).write_text(rows)
        print(f"{name} {len(rows.splitlines())} native cases")
    print((out / "proof.log").read_text(), end="")


if __name__ == "__main__":
    main()
