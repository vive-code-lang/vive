"""Build a public FFmpeg hardware-decoder client and compare downloaded frames."""
import argparse
import filecmp
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def build_client(build, output):
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from avclient import client_link
    cmd = client_link(build, cross_windows=(build / "ffprobe.exe").exists())
    index = cmd.index("-o")
    src = (build / "src").resolve()
    fixture = Path(__file__).resolve().with_name("hardware_decode.c")
    subprocess.run([*cmd[:index], "-std=c17", "-D_GNU_SOURCE", "-I" + str(build), "-I" + str(src),
                    "-o", output, fixture, *cmd[index+2:]], cwd=build, check=True)


def compare(a):
    a.work.mkdir(parents=True, exist_ok=True)
    samples = sorted(a.inputs)
    complete = frames = pixels = 0
    for src in samples:
        with tempfile.TemporaryDirectory(dir=a.work) as scratch:
            outputs, statuses = [], []
            for variant, client in (("stock", a.stock), ("vive", a.vive)):
                out = Path(scratch) / (variant + ".frames")
                with out.open("wb") as dst:
                    args = [client, a.decoder, a.device_type, a.pixel_format, a.device, src]
                    if a.wine:
                        args = [a.wine, *args[:-1], "Z:" + str(src.resolve())]
                    run = subprocess.run(args, stdout=dst, stderr=subprocess.PIPE, text=True)
                (a.work / f"{src.name}.{variant}.log").write_text(run.stderr)
                summary = run.stderr.rstrip().splitlines()[-1] if run.stderr else ""
                outputs.append(out)
                statuses.append((run.returncode, summary))
            if statuses[0] != statuses[1] or not filecmp.cmp(*outputs, shallow=False):
                raise RuntimeError(f"{src.name}: hardware output differs {statuses}")
            status, summary = statuses[0]
            m = re.fullmatch(r"(\w+) (-?\d+), (\d+) frames, (\d+) pixel bytes", summary)
            if not m:
                raise RuntimeError(f"{src.name}: {summary}")
            complete += status == 0
            frames += int(m[3]); pixels += int(m[4])
            print(f"{src.name}: {summary}", flush=True)
    if not complete or not pixels:
        raise RuntimeError("the selected hardware device did not decode a recording")
    print(f"{complete}/{len(samples)} fully decoded, {frames} actual hardware frames and {pixels} pixel bytes match")

def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="command", required=True)
    b = sub.add_parser("build")
    b.add_argument("build", type=lambda s: Path(s).resolve())
    b.add_argument("output", type=lambda s: Path(s).resolve())
    c = sub.add_parser("compare")
    for name in ("stock", "vive", "work"):
        c.add_argument("--" + name, type=lambda s: Path(s).resolve(), required=True)
    for name in ("decoder", "device-type", "pixel-format"):
        c.add_argument("--" + name, required=True)
    c.add_argument("--device", default="-", help="adapter or render node; omit for the default device")
    c.add_argument("--wine", type=Path, help="run Windows clients under Wine with host inputs on Z:")
    c.add_argument("inputs", nargs="+", type=Path)
    a = p.parse_args()
    if a.command == "build":
        build_client(a.build, a.output)
    else:
        compare(a)

if __name__ == "__main__":
    main()
