"""Compare the real DCT/DST families with raw and defined native Q31 controls."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link
from upstream.packages.tx_codelets import package


def corrected_library(build, work):
    source = work / "source"
    avutil = source / "libavutil"
    avutil.mkdir(parents=True, exist_ok=True)
    original = (build / "src/libavutil").resolve()
    for name in ("tx_int32.c", "tx_template.c"):
        shutil.copyfile(original / name, avutil / name)
    for name in package.native_patches:
        subprocess.run(["git", "apply", "--include=libavutil/tx_template.c", HERE / name],
                       cwd=source, env=os.environ | {"GIT_CEILING_DIRECTORIES": str(work)}, check=True)

    target = "libavutil/tx_int32.o"
    recipe = subprocess.check_output(
        ["make", "-n", "V=1", "-W", "src/libavutil/tx_int32.c", target], cwd=build, text=True)
    command = shlex.split(next(line for line in recipe.splitlines() if f" -c -o {target} " in line))
    obj = work / "tx_int32.o"
    command[command.index("-o") + 1] = obj
    command[-1] = avutil / "tx_int32.c"
    command[1:1] = ["-iquote", original]
    for flag, dest in (("-MF", obj.with_suffix(".d")), ("-MT", obj)):
        if flag in command:
            command[command.index(flag) + 1] = dest
    subprocess.run(command, cwd=build, check=True)
    library = work / "libavutil.a"
    shutil.copyfile(build / "libavutil/libavutil.a", library)
    subprocess.run(["ar", "rcs", library, obj], check=True)
    return library


def transcript(build, work, name):
    executable = work / name
    command = client_link(build)
    command[command.index("-o") + 1] = executable
    command[1:1] = ["-std=c11", "-I.", "-Isrc", str(HERE / "dct_probe.c")]
    if name == "defined":
        command[command.index("-lavutil")] = corrected_library(build, work)
    subprocess.run(command, cwd=build, check=True)
    return subprocess.check_output([executable])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stock", type=Path, required=True)
    cli.add_argument("--vive", type=Path, required=True)
    cli.add_argument("--work", type=Path, required=True)
    args = cli.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor() as pool:
        raw, defined, checked = pool.map(
            transcript, (args.stock.resolve(), args.stock.resolve(), args.vive.resolve()),
            (work, work, work), ("raw", "defined", "vive"))
    changed = sum(a != b for a, b in zip(raw, defined)) + abs(len(raw) - len(defined))
    print(f"The native arithmetic corrections changed {changed:,} transcript bytes.")
    if defined != checked:
        first = next((i for i, (a, b) in enumerate(zip(defined, checked)) if a != b),
                     min(len(defined), len(checked)))
        raise SystemExit(f"Surface first differs from the defined native control at byte {first:,}.")
    print(f"Matched {len(checked):,} bytes from the real DCT and DST clients.")
