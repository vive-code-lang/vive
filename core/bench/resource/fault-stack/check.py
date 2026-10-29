"""Compare the reference machine's receipts to actual allocation frees at a recursive fault."""
import argparse
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def check_returns(core, build, out, cc, flags):
    source = HERE / "returns.vive"
    with (out / "return_generated.c").open("w") as target:
        subprocess.run([build / "bin/nativeC", "export", source, "main", "vive_return_custody"],
                       stdout=target, check=True)
    subprocess.run([cc, "-std=c11", "-O2", *flags, "-I", out, "-I", core / "runtime",
                    HERE / "returns.c", "-o", out / "returns"], check=True)
    rows = []
    for deny in range(4):
        result = json.loads(subprocess.check_output([build / "bin/vive", "run", source,
                                                     "--deny-allocation", str(deny)]))
        if result != ({"status": "ok", "result": 48} if deny == 3 else {"status": "err", "result": None}):
            raise ValueError(f"replacement/consumption at allocation {deny}: {result}")
        word = (1 << 64) - 1 if result["result"] is None else result["result"]
        rows.append(f"{deny} {result['status']} {word}\n")
    model = "".join(rows)
    native = subprocess.check_output([out / "returns"], text=True)
    (out / "returns-reference.tsv").write_text(model)
    (out / "returns-native.tsv").write_text(native)
    if model != native:
        raise ValueError(f"replacement/consumption differs in {out}")
    print("4 replacement/consumption histories matched")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--source", type=Path, default=HERE / "stack.vive")
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    core, out = args.core.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    build = core / ".lake/build"
    source = args.source.resolve()
    with (out / "generated.c").open("w") as target:
        subprocess.run([build / "bin/nativeC", "export", source, "fault_stack", "vive_fault_stack"],
                       stdout=target, check=True)
    env = {**os.environ, "LEAN_PATH": str(build / "lib/lean")}
    with (out / "reference.tsv").open("wb") as target:
        subprocess.run([args.lean, "--run", HERE / "Observe.lean", source], env=env, stdout=target, check=True)
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else []
    subprocess.run([args.cc, "-std=c11", "-O2", *flags, "-I", out, "-I", core / "runtime",
                    HERE / "host.c", "-o", out / "native"], check=True)
    with (out / "native.tsv").open("wb") as target:
        subprocess.run([out / "native"], stdout=target, check=True)
    reference = (out / "reference.tsv").read_bytes()
    if reference != (out / "native.tsv").read_bytes():
        raise ValueError(f"reference and native release traces differ in {out}")
    print(f"{len(reference.splitlines())} recursive fault and refusal histories matched")

    check_returns(core, build, out, args.cc, flags)


if __name__ == "__main__":
    main()
