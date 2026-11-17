"""Compare each private predictor with the unmodified stock implementation."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
NAMES = ("mc", "mc_scaled", "mc_uni", "mc_uni_scaled", "mc_bi", "mc_bi_scaled", "luma_prof_uni", "luma_prof_bi")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    stock = args.stock.resolve()
    src = (stock / "src").resolve()
    original = (src / "libavcodec/vvc/inter.c").read_text()
    original = original[:original.index("static int pred_get_refs(")]
    with tempfile.TemporaryDirectory() as directory:
        out = Path(directory)
        aliases = "".join(f"#define {n} stock_{n}\n" for n in NAMES)
        undefs = "".join(f"#undef {n}\n" for n in NAMES)
        (out / "stock_inter.inc").write_text(aliases + original + undefs)
        # The pinned weighted-scaled callback reads the offset as the output height.
        # Share its corrected native pixel control under the stock and Surface schedules.
        tree = out / "libavcodec/vvc"
        tree.mkdir(parents=True)
        for name in ("dsp.c", "dsp_template.c", "inter_template.c"):
            shutil.copyfile(src / "libavcodec/vvc" / name, tree / name)
        patch = HERE.parent / "vvc_scaled_filters/native-weighted-scaled.patch"
        subprocess.run(["git", "apply", str(patch)], cwd=out, check=True)
        exe = out / "check"
        subprocess.run([args.cc, "-O2", "-Dff_vvc_dsp_init=probe_weighted_dsp_init", "-I", out, "-I", HERE, "-I", stock, "-I", src,
                        "-I", src / "libavcodec/vvc", HERE / "check.c", tree / "dsp.c", args.archive,
                        stock / "libavcodec/libavcodec.a", stock / "libavutil/libavutil.a",
                        "-lm", "-lz", "-pthread", "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    main()
