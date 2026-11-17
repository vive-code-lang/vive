"""Compare AAC public setup, diagnostics, packet bytes and send/receive state."""
import argparse
import filecmp
from pathlib import Path
import shlex
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def client(build, root, name):
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line)
    command = [*shlex.split(config["CC"]), "-std=c17", "-O2", "-I", build, "-I", build / "src",
               HERE / f"{name}.c", build / "libavcodec/libavcodec.a", build / "libavutil/libavutil.a"]
    command.extend(shlex.split(config.get("LDFLAGS", "")))
    for option in ("EXTRALIBS-avcodec", "EXTRALIBS-avutil"):
        command.extend(shlex.split(config.get(option, "")))
    binary = root / name
    subprocess.run([*command, "-o", binary], cwd=build, check=True)
    return binary


def run(build, root):
    root.mkdir()
    with (root / "trace").open("wb") as out:
        subprocess.run([client(build, root, "frame"), root / "packets"], stdout=out, check=True)
    with (root / "setup-trace").open("wb") as out:
        subprocess.run([client(build, root, "setup")], stdout=out, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as work:
        root = Path(work)
        for name, build in (("stock", args.stock), ("candidate", args.candidate)):
            run(build.resolve(), root / name)
        for name in ("trace", "packets", "setup-trace"):
            if not filecmp.cmp(root / "stock" / name, root / "candidate" / name, shallow=False):
                raise SystemExit(f"stock and candidate {name} differ")
        summary = [line.split() for line in (root / "stock/trace").read_text().splitlines()
                   if line.startswith("END ")]
        sums = [sum(int(line[i]) for line in summary) for i in (3, 4, 5, 7)]
        print(f"{len(summary)} matched public encoder histories, {sums[0]} packets, {sums[1]} EINVAL, "
              f"{sums[2]} send EAGAIN, {sums[3]} packets after refusal, "
              f"{(root / 'stock/packets').stat().st_size} payload/config/side-data bytes")
        setup = (root / "stock/setup-trace").read_text().splitlines()
        results = [int(line.split()[1]) for line in setup if line.startswith("result ")]
        diagnostics = sum(line.startswith("log ") for line in setup)
        print(f"{len(results)} matched encoder initializations, {sum(rc < 0 for rc in results)} refusals, "
              f"{diagnostics} diagnostic records")


if __name__ == "__main__":
    main()
