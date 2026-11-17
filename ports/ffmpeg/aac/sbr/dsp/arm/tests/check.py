"""Compare all ARMv7 SBR DSP callbacks, registered decoders and upstream FATE references."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def callbacks(stock, library, temporary, execute):
    lines = subprocess.check_output(["make", "-snW", "libavformat/libavformat.a", "V=1", "ffprobe_g"],
                                    cwd=stock, text=True).splitlines()
    link, = [line for line in lines if " -o ffprobe_g " in line]
    cmd = [arg for arg in shlex.split(link) if not (arg.startswith("fftools/") and arg.endswith(".o"))]
    cmd[1:1] = ["-std=c11", "-DHAVE_AV_CONFIG_H", "-DUSE_FIXED=0", "-I", stock,
                "-I", stock / "src", "-I", library.parent, HERE / "callbacks.c", library]
    binary = temporary / "callbacks"
    cmd[cmd.index("-o") + 1] = binary
    subprocess.run(cmd, cwd=stock, check=True)
    subprocess.run([*execute, binary], check=True)


def decoders(stock, checked, samples, execute, ar):
    for b, want in ((stock, True), (checked, False)):
        members = subprocess.check_output([ar, "t", b / "libavcodec/libavcodec.a"], text=True)
        if any(Path(m).name == "sbrdsp_neon.o" for m in members.splitlines()) != want:
            raise ValueError(f"{b} has unexpected ARM SBR assembly membership")
    names = ("al_sbr_cm_48_2", "al_sbr_cm_48_5.1", "al_sbr_sr_48_2_fsaac48",
             "al_sbr_ps_04_new", "al_sbr_ps_06_new")
    count = 0
    for name in names:
        src = samples / "aac" / (name + ".mp4")
        for flags in ([], ["-cpuflags", "0"]):
            args = ["-nostdin", "-v", "error", "-xerror", *flags, "-threads", "1", "-c:a", "aac",
                    "-i", src, "-map", "0:a:0", "-c:a", "pcm_f32le", "-f", "f32le", "-"]
            a, b = [subprocess.check_output([*execute, build / "ffmpeg", *args]) for build in (stock, checked)]
            if not a or a != b:
                raise ValueError(f"{name}, {flags}: raw float32 PCM differs")
            count += len(a) // 4
    print(f"10 complete decodes matched {count} float32 PCM samples")
    targets = ("aac-al_sbr_hq_cm_48_2", "aac-al_sbr_hq_cm_48_5.1", "aac-al_sbr_hq_sr_48_2_fsaac48",
               "aac-al_sbr_ps_04_ur", "aac-al_sbr_ps_06_ur", "checkasm-sbrdsp")
    make = ["make", "-j", f"SAMPLES={samples}"]
    if execute:
        make.append("TARGET_EXEC=" + shlex.join(str(arg) for arg in execute))
    subprocess.run([*make, *("fate-" + t for t in targets)], cwd=checked, check=True)
    for target in targets:
        rep = checked / "tests/data/fate" / (target + ".rep")
        if rep.read_text().split(":")[:2] != [target, "0"]:
            raise ValueError(f"{target}: missing or failing FATE receipt")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "library", "samples"):
        p.add_argument(name, type=Path)
    p.add_argument("--target-exec", default="")
    p.add_argument("--ar", default="ar")
    args = p.parse_args()
    stock, checked, library, samples = [d.resolve() for d in (args.stock, args.checked, args.library, args.samples)]
    execute = shlex.split(args.target_exec)
    with tempfile.TemporaryDirectory() as tmp:
        callbacks(stock, library, Path(tmp), execute)
    decoders(stock, checked, samples, execute, args.ar)
