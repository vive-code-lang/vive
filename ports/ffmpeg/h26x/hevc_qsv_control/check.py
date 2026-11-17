"""Run HEVC Quick Sync CPU controls against the pinned FFmpeg callbacks."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def observe(build, sdk, link, checked, scratch):
    source = (build / "src/libavcodec/qsvenc_hevc.c").read_text()
    scratch.mkdir()
    context = source[source.index("enum LoadPlugin {"):source.index("static int generate_fake_vps(")]
    functions = source[source.index("static int qsv_hevc_set_encode_ctrl("):source.index("static int qsv_enc_frame(")]
    (scratch / "qhc-context.inc").write_text(context)
    (scratch / "qhc-functions.inc").write_text(functions)
    archive = str(link / "libvive_hevc_qsv_control.a") if checked else ""
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "probe.mk", "qhc-probe",
                    f"QHC_SDK={sdk}", f"QHC_TMP={scratch}", f"QHC_LINK={link}",
                    f"QHC_ARCHIVE={archive}", f"QHC_CHECKED={int(checked)}"], cwd=build, check=True)
    return subprocess.check_output([scratch / "probe"], text=True).splitlines()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path, help="configured, built upstream FFmpeg")
    cli.add_argument("link", type=Path, help="directory produced by build.py")
    cli.add_argument("--sdk", type=Path, required=True, help="SDK include directory containing mfxvideo.h")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        outputs = [observe(args.stock.resolve(), args.sdk.resolve(), args.link.resolve(), checked,
                           Path(tmp) / str(checked)) for checked in (False, True)]
    if len(outputs[0]) != len(outputs[1]):
        raise RuntimeError(f"callback count differs {len(outputs[0])} vs {len(outputs[1])}")
    for stock, vive in zip(*outputs):
        if stock != vive:
            raise AssertionError(f"stock {stock}\nVive  {vive}")
    frames = sum(row.startswith("F ") for row in outputs[0])
    print(f"{frames} frame controls and {len(outputs[0]) - frames} session initializers matched")


if __name__ == "__main__":
    main()
