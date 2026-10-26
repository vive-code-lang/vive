"""Build the checked command-line parser and relink the actual pinned FFmpeg tool."""
import argparse
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def library(out, native, cc, runtime=None, source=None, sanitize=False):
    runtime = runtime or ROOT / "core/runtime"
    source = source or HERE / "options.vive"
    include = out / "include"
    include.mkdir(parents=True, exist_ok=True)
    for header in ("ffcli.h", "ffcli_adapter.h"):
        shutil.copyfile(HERE / header, include / header)
    flags = ["-O2", "-fPIC", "-I", str(runtime)]
    if sanitize:
        flags += ["-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    objects = []
    for name in ("ff_cli_split", "ff_cli_key"):
        c = out / (name + ".c")
        with c.open("w") as output:
            subprocess.run([native, "export", source, name, "vive_" + name,
                            "--trust-foreign-module", source], stdout=output, check=True)
        obj = c.with_suffix(".o")
        subprocess.run([cc, *flags, "-c", c, "-o", obj], check=True)
        objects.append(obj)
    archive = out / "libvive_fftools.a"
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    return archive


def relink(stock, out, native, cc, source=None, sanitize=False, allocation_control=None):
    # Only cmdutils is replaced. Keep the original registered options, filters
    # and codecs, exact platform libraries and the rest of the upstream tool.
    version = subprocess.check_output([stock / "ffmpeg", "-version"], text=True).splitlines()[0]
    if not version.startswith("ffmpeg version 8.1.1 "):
        raise ValueError(version)
    upstream = (stock / "src").resolve()
    out.mkdir(parents=True, exist_ok=True)
    archive = library(out, native, cc, source=source, sanitize=sanitize)
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        overlay = Path(tmp)
        (overlay / "fftools").mkdir()
        donor = upstream / "fftools/cmdutils.c"
        changed = overlay / "fftools/cmdutils.c"
        shutil.copyfile(donor, changed)
        env = {**os.environ, "GIT_CEILING_DIRECTORIES": str(overlay.parent)}
        subprocess.run(["git", "apply", "--include=fftools/cmdutils.c", HERE / "ffmpeg.patch"],
                       cwd=overlay, env=env, check=True)
        if allocation_control:
            # Cap libavutil only after the context was initialized so the first
            # add_opt or finish_group runs its real allocation failure path.
            start = '    av_log(NULL, AV_LOG_DEBUG, "Splitting the commandline.\\n");'
            text = changed.read_text()
            if text.count(start) != 1:
                raise ValueError("cannot locate split_commandline's initialized context")
            changed.write_text(text.replace(start, start + "\n    av_max_alloc(1);"))
        config = (stock / "config.h").read_text()
        (overlay / "config.h").write_text(config + f"\n#define CONFIG_LIBVIVE_FFTOOLS {int(allocation_control != 'stock')}\n")
        # FFmpeg's own Makefile supplies its platform-specific C and linker flags.
        def recipe(prerequisite, target, needle):
            lines = subprocess.check_output(["make", "-snW", prerequisite, "V=1", target],
                                           cwd=stock, text=True, env=env).splitlines()
            line, = [line for line in lines if needle in line]
            return shlex.split(line)
        cmd = recipe(str(donor), "fftools/cmdutils.o", " -o fftools/cmdutils.o ")
        obj = out / "cmdutils.o"
        cmd[cmd.index("-o") + 1] = str(obj)
        # Redirect compiler-generated dependency files out of the stock tree.
        for i, item in enumerate(cmd):
            if item.endswith("/cmdutils.d"):
                cmd[i] = out / "cmdutils.d"
            if item.endswith("/cmdutils.c"):
                cmd[i] = changed
        cmd[1:1] = ["-I", overlay, "-I", out / "include", "-I", upstream / "fftools"]
        sanitizer = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"] if sanitize else []
        subprocess.run([*cmd, *sanitizer], cwd=stock, check=True)
        link = recipe("libavformat/libavformat.a", "ffmpeg_g", " -o ffmpeg_g ")
        link[link.index("fftools/cmdutils.o")] = obj
        exe = out / "ffmpeg"
        link[link.index("ffmpeg_g")] = exe
        subprocess.run([*link, archive, *sanitizer], cwd=stock, check=True)
    return exe


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock-build", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--native-c", type=Path, required=True)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--mutate-marker", action="store_true", help="use a test-only checked source that treats -- as a filename")
    p.add_argument("--allocation-control", choices=("stock", "checked"), help="test real allocation refusal inside grouping")
    args = p.parse_args()
    out = args.out.resolve()
    source = None
    if args.mutate_marker:
        out.mkdir(parents=True, exist_ok=True)
        source = out / "marker.vive"
        original = (HERE / "options.vive").read_text()
        branch = "eq c 0 -> marker ordinary"
        if original.count(branch) != 1:
            raise ValueError("cannot identify the checked end-of-options decision")
        source.write_text(original.replace(branch, "eq c 0 -> output ordinary"))
    print(relink(args.stock_build.resolve(), out, args.native_c.resolve(), args.cc, source, args.sanitize, args.allocation_control))
