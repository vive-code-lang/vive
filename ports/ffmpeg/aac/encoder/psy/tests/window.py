"""Compare window decisions and complete retained histories against the pinned psychoacoustic model."""
import argparse
from pathlib import Path
import shlex
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def original_window(source):
    c = source.read_text()
    declarations = c[:c.index("static float lame_calc_attack_threshold")]
    group = c.index("static const uint8_t window_grouping")
    groups = c[group:c.index("};", group) + 2]
    hp = c.index("static void psy_hp_filter")
    fir = c[hp:c.index("\n}", hp) + 2]
    selector = c[c.index("static void lame_apply_block_type"):c.index("const FFPsyModel ff_aac_psy_model")]
    return declarations + groups + "\n" + fir + "\n" + selector.replace("psy_lame_window(", "original_window(")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("link", type=Path)
    parser.add_argument("--archive", default="libvive_aac_encoder_psy.a")
    parser.add_argument("--sanitizers", action="store_true")
    args = parser.parse_args()
    stock, link = args.stock.resolve(), args.link.resolve()
    src = stock / "src"
    variables = dict(line.split("=", 1) for line in (stock / "ffbuild/config.mak").read_text().splitlines()
                     if "=" in line)
    with TemporaryDirectory() as work:
        out = Path(work)
        (out / "stock_window.inc").write_text(original_window(src / "libavcodec/aacpsy.c"))
        cmd = [*shlex.split(variables["CC"]), "-std=c17", "-O3", "-fno-math-errno",
               "-DHAVE_AV_CONFIG_H", "-I", stock, "-I", src, "-I", src / "libavcodec",
               "-I", HERE.parent, "-I", link, "-I", out]
        if args.sanitizers:
            cmd.extend(("-fsanitize=address,undefined", "-fno-sanitize-recover=all"))
        libs = [stock / "libavutil/libavutil.a", *shlex.split(variables.get("EXTRALIBS-avutil", ""))]
        subprocess.run([*cmd, HERE / "window.c", link / args.archive, *libs, "-o", out / "window"], check=True)
        subprocess.run([out / "window"], check=True)


if __name__ == "__main__":
    main()
