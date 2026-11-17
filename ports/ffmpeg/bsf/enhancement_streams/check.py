"""Compare public AVBSF observations from configured stock and checked builds."""
import argparse
import filecmp
from pathlib import Path
import shlex
import subprocess

HERE = Path(__file__).resolve().parent


def run(build, link, out):
    out.mkdir(parents=True, exist_ok=True)
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line)
    cmd = [*shlex.split(config["CC"]), "-std=c17", "-I", build, "-I", build / "src",
           HERE / "client.c", build / "libavcodec/libavcodec.a", build / "libavutil/libavutil.a"]
    if link:
        cmd.extend(["-L", link])
        for caller, names in (("dovi_rpu", ("enh_dovi_hevc", "enh_dovi_av1", "enh_dovi_config")),
                              ("lcevc_metadata", ("enh_lcevc_fragment",)),
                              ("media100_to_mjpegb", ("enh_media100",))):
            obj = build / f"libavcodec/bsf/{caller}.o"
            symbols = subprocess.check_output(["nm", "-u", obj], text=True).splitlines()
            imports = {line.split()[-1].lstrip("_") for line in symbols if line.split()}
            for name in names:
                if "vive_" + name not in imports:
                    raise RuntimeError(f"{obj} does not import vive_{name}")
    for name in ("EXTRALIBS-avcodec", "EXTRALIBS-avutil"):
        cmd.extend(shlex.split(config.get(name, "")))
    exe = out / "client"
    subprocess.run([*cmd, "-o", exe], check=True)
    with (out / "trace").open("wb") as trace:
        subprocess.run([exe, out / "packets.bin"], stdout=trace, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "link", "out"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    for name, link in (("stock", None), ("checked", args.link.resolve())):
        run(getattr(args, name).resolve(), link, out / name)
    for name in ("trace", "packets.bin"):
        if not filecmp.cmp(out / "stock" / name, out / "checked" / name, shallow=False):
            raise SystemExit(f"{name} differs")
    print((out / "checked/trace").read_text().splitlines()[-1])
    print(f"Matched {(out / 'checked/packets.bin').stat().st_size} payload and side-data bytes")


if __name__ == "__main__":
    main()
