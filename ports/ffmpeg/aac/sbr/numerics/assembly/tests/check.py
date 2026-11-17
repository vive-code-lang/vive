"""Check the registered SBR assembly workers against an unchanged FFmpeg 8.1.1 build."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[4]))
from upstream.avclient import client_link


def states(stock, link, library, tmp):
    for kind, unit in (("float", "aacsbr"), ("fixed", "aacsbr_fixed")):
        source = (stock / "src/libavcodec" / (unit + ".c")).read_text()
        start = source.index("static void sbr_hf_assemble(")
        worker = source[start:source.index("\n}", start) + 2]
        (tmp / "pinned_assembly.h").write_text(worker.replace("sbr_hf_assemble(", "pinned_assemble(", 1))
        cmd = client_link(stock)
        cmd[1:1] = ["-std=c11", "-DHAVE_AV_CONFIG_H", f"-DUSE_FIXED={int(kind == 'fixed')}",
                    "-I", stock, "-I", stock / "src", "-I", tmp, "-I", link, HERE / "state.c", library]
        exe = tmp / kind
        cmd[cmd.index("-o") + 1] = exe
        subprocess.run(cmd, cwd=stock, check=True)
        subprocess.run([exe], check=True)


def registered(stock, checked, samples):
    for unit, kind in (("aacsbr", "float"), ("aacsbr_fixed", "fixed")):
        listing = subprocess.check_output(["nm", "-u", checked / "libavcodec" / (unit + ".o")], text=True)
        if "vive_aac_sbr_assemble_" + kind not in listing:
            raise ValueError(f"{unit} does not import checked assembly")
    recordings = ("al_sbr_cm_48_2", "al_sbr_cm_48_5.1", "al_sbr_sr_48_2_fsaac48",
                  "al_sbr_ps_04_new", "al_sbr_ps_06_new")
    cases = total = 0
    for name in recordings:
        for decoder in ("aac", "aac_fixed"):
            fmt = "f32le" if decoder == "aac" else "s32le"
            for flags in ([], ["-cpuflags", "0"]):
                args = ["-nostdin", "-v", "error", "-xerror", *flags, "-threads", "1", "-c:a", decoder,
                        "-i", samples / "aac" / (name + ".mp4"), "-map", "0:a:0", "-c:a", "pcm_" + fmt, "-f", fmt, "-"]
                a, b = [subprocess.check_output([build / "ffmpeg", *args]) for build in (stock, checked)]
                if not a or a != b:
                    raise ValueError(f"{name} {decoder} {flags}: decoded PCM differs")
                cases += 1
                total += len(a) // 4
    print(f"{cases} full decodes match on {total} PCM samples")
    targets = ("aac-al_sbr_hq_cm_48_2", "aac-al_sbr_hq_cm_48_5.1", "aac-al_sbr_hq_sr_48_2_fsaac48")
    targets += tuple(t.replace("aac-", "aac-fixed-") for t in targets)
    targets += ("aac-al_sbr_ps_04_ur", "aac-al_sbr_ps_06_ur")
    subprocess.run(["make", "-j", f"SAMPLES={samples}", *("fate-" + t for t in targets)], cwd=checked, check=True)
    for target in targets:
        rep = checked / "tests/data/fate" / (target + ".rep")
        if rep.read_text().split(":")[:2] != [target, "0"]:
            raise ValueError(f"{target} did not pass")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "checked", "library", "samples"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    stock, checked, library, samples = [p.resolve() for p in (args.stock, args.checked, args.library, args.samples)]
    with tempfile.TemporaryDirectory() as directory:
        states(stock, library.parent, library, Path(directory))
    registered(stock, checked, samples)
