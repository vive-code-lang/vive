"""Compare HEVC Quick Sync CPU controls with the pinned FFmpeg callbacks."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from qsv.probe import compare


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path, help="configured, built upstream FFmpeg")
    cli.add_argument("link", type=Path, help="directory produced by build.py")
    cli.add_argument("--sdk", type=Path, required=True, help="SDK include directory containing mfxvideo.h")
    args = cli.parse_args()
    source = (args.stock / "src/libavcodec/qsvenc_hevc.c").read_text()
    context = source[source.index("enum LoadPlugin {"):source.index("static int generate_fake_vps(")]
    functions = source[source.index("static int qsv_hevc_set_encode_ctrl("):source.index("static int qsv_enc_frame(")]
    rows = compare(args.stock, args.sdk, args.link / "libvive_hevc_qsv_control.a", HERE / "control_probe.c",
                   {"qhc-context.inc": context, "qhc-functions.inc": functions})
    frames = sum(row.startswith("F ") for row in rows)
    print(f"{frames} frame controls and {len(rows) - frames} session initializers matched")
