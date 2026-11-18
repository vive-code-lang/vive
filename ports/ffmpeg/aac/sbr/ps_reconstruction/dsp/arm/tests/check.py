"""Compare the registered PS NEON callbacks with pinned assembly and real HE-AAC recordings."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def direct(stock, library, directory, execute):
    lines = subprocess.check_output(["make", "-snW", "libavformat/libavformat.a", "V=1", "ffprobe_g"],
                                    cwd=stock, text=True).splitlines()
    line, = [s for s in lines if " -o ffprobe_g " in s]
    cmd = [s for s in shlex.split(line) if not (s.startswith("fftools/") and s.endswith(".o"))]
    cmd[1:1] = ["-std=c11", "-DHAVE_AV_CONFIG_H", "-DUSE_FIXED=0", "-I", stock,
                "-I", stock / "src", "-I", library.parent, HERE / "callbacks.c", library]
    target = directory / "callbacks"
    cmd[cmd.index("-o") + 1] = target
    subprocess.run(cmd, cwd=stock, check=True)
    subprocess.run([*execute, target], check=True)


def registered(stock, checked, samples, execute, ar):
    for build, original in ((stock, True), (checked, False)):
        members = subprocess.check_output([ar, "t", build / "libavcodec/libavcodec.a"], text=True).splitlines()
        if any(Path(m).name == "aacpsdsp_neon.o" for m in members) != original:
            raise ValueError(f"{build}: unexpected stock NEON object selection")
    n = 0
    for name in ("04", "06"):
        source = samples / "aac" / ("al_sbr_ps_" + name + "_new.mp4")
        for flags in ([], ["-cpuflags", "0"]):
            args = ["-nostdin", "-v", "error", "-xerror", *flags, "-threads", "1", "-c:a", "aac",
                    "-i", source, "-map", "0:a:0", "-c:a", "pcm_f32le", "-f", "f32le", "-"]
            original, result = [subprocess.check_output([*execute, b / "ffmpeg", *args]) for b in (stock, checked)]
            if not original or original != result:
                raise ValueError(f"{source.name}, {flags}: decoded float32 PCM differs")
            n += len(result) // 4
    print(f"Four complete decodes match all {n} float32 PCM samples")
    targets = ("aac-al_sbr_ps_04_ur", "aac-al_sbr_ps_06_ur", "checkasm-aacpsdsp")
    command = ["make", "-j", f"SAMPLES={samples}"]
    if execute:
        command.append("TARGET_EXEC=" + shlex.join(str(v) for v in execute))
    subprocess.run([*command, *("fate-" + t for t in targets)], cwd=checked, check=True)
    for target in targets:
        summary = checked / "tests/data/fate" / (target + ".rep")
        if summary.read_text().split(":")[:2] != [target, "0"]:
            raise ValueError(f"{target}: missing or failing FATE report")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "checked", "library", "samples"):
        p.add_argument(arg, type=Path)
    p.add_argument("--target-exec", default="")
    p.add_argument("--ar", default="ar")
    args = p.parse_args()
    stock, checked, library, samples = [v.resolve() for v in (args.stock, args.checked, args.library, args.samples)]
    execute = shlex.split(args.target_exec)
    with tempfile.TemporaryDirectory() as tmp:
        direct(stock, library, Path(tmp), execute)
    registered(stock, checked, samples, execute, args.ar)
