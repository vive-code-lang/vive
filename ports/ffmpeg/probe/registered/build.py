"""Relink the pinned, fully configured FFprobe with its checked report controller."""
import argparse
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT))
from avutil.local_exports import archive_exports

GROUPS = {"sections": ("ffprobe_read_plan", "ffprobe_media_section", "ffprobe_mark_section", "ffprobe_resolve_sections"),
          "read": ("ffprobe_packets",), "file": ("ffprobe_report",), "entries": ("ffprobe_entries", "ffprobe_formatter", "ffprobe_dump_format")}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)
WRITERS = ("compact", "flat", "ini", "json", "xml")
OBJECTS = ("fftools/ffprobe",) + tuple("fftools/textformat/tf_" + w for w in WRITERS)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        shutil.copyfile(header, out / header.name)
    groups = [(HERE / (name + ".vive"), roots, tuple(HERE / (module + ".vive") for module in (("entries","sections") if name == "entries" else (name,)))) for name, roots in GROUPS.items()]
    groups.append((HERE.parent / "text.vive", ("probe_escape_bytes", "probe_quote"), ()))
    return archive_exports(out, compiler, runtime, cc, "vive_ffprobe.h", "libvive_ffprobe.a", groups)


def build(stock, out, compiler, cc):
    stock, out = stock.resolve(), out.resolve()
    upstream = (stock / "src").resolve()
    version = subprocess.check_output([stock / "ffprobe", "-version"], text=True).splitlines()[0]
    if not version.startswith("ffprobe version 8.1.1 "):
        raise ValueError(f"expected the pinned FFprobe 8.1.1 build, found {version}")
    out.mkdir(parents=True, exist_ok=True)
    archive = library(out / "link", compiler.resolve(), cc, CORE / "runtime")

    def recipe(prerequisite, target):
        commands = subprocess.check_output(["make", "-snW", str(prerequisite), "V=1", target],
                                           cwd=stock, text=True).splitlines()
        line, = [line for line in commands if f" -o {target} " in line]
        return shlex.split(line)

    with TemporaryDirectory(dir=out) as tmp:
        overlay = Path(tmp)
        sources = [name + ".c" for name in OBJECTS]
        for name in sources:
            (overlay / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(upstream / name, overlay / name)
        subprocess.run(["git", "apply", *("--include=" + name for name in sources), HERE / "ffmpeg.patch"],
                       cwd=overlay, env={**os.environ, "GIT_CEILING_DIRECTORIES": str(overlay.parent)}, check=True)
        config = (stock / "config.h").read_text()
        (overlay / "config.h").write_text(config + "\n#undef CONFIG_LIBVIVE_FFPROBE\n#define CONFIG_LIBVIVE_FFPROBE 1\n")
        link = recipe("libavformat/libavformat.a", "ffprobe_g")
        for base in OBJECTS:
            name, obj = base + ".c", base + ".o"
            dependencies = (stock / (base + ".d")).read_text().split()
            prerequisite = next(item for item in dependencies if item.endswith("/" + name) or item == name)
            command = recipe(prerequisite, obj)
            built = out / (base.replace("/", "-") + ".o")
            for i, arg in enumerate(command):
                if arg == obj: command[i] = str(built)
                elif arg.endswith("/" + name) or arg == name: command[i] = str(overlay / name)
                elif arg.endswith(base + ".d"): command[i] = str(built.with_suffix(".d"))
            command[1:1] = ["-I", overlay, "-I", out / "link", "-I", (upstream / name).parent]
            subprocess.run(command, cwd=stock, check=True)
            link[link.index(obj)] = str(built)
        exe = out / "ffprobe"
        link[link.index("ffprobe_g")] = str(exe)
        subprocess.run([*link, archive], cwd=stock, check=True)
    return exe


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock-build", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    print(build(args.stock_build, args.out, args.native_c, args.cc))
