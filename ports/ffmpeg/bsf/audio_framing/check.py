"""Compare the two registered filters using an AVBSF client linked to each build."""
import argparse
from pathlib import Path
import shlex
import subprocess

HERE = Path(__file__).resolve().parent


def capture(build, output, filters):
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and ":=" not in line)
    command = shlex.split(config["CC"])
    command += ["-O2", "-I.", "-I" + config["SRC_PATH"], HERE / "client.c",
                "libavcodec/libavcodec.a", "libavutil/libavutil.a"]
    for name in ("LDFLAGS", "EXTRALIBS-avcodec", "EXTRALIBS-avutil"):
        command += shlex.split(config[name])
    binary = output.with_suffix(".client")
    subprocess.run([*command, "-o", binary], cwd=build, check=True)
    with output.open("wb") as trace:
        subprocess.run([binary, *filters], stdout=trace, check=True)
    return output.read_bytes()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--checked", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--filter", choices=("ahx_to_mp2", "opus_metadata"))
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    filters = [args.filter] if args.filter else []
    stock = capture(args.stock.resolve(), out / "stock.trace", filters)
    checked = capture(args.checked.resolve(), out / "checked.trace", filters)
    if stock != checked:
        raise SystemExit(f"AVBSF output differs. Compare {out / 'stock.trace'} and {out / 'checked.trace'}.")
    print(stock.splitlines()[-1].decode())


if __name__ == "__main__":
    main()
