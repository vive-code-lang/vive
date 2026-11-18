"""Use a pinned FFmpeg build's libraries and platform link flags for a Vive CLI."""
from pathlib import Path
import tempfile
import shlex
import subprocess


# Keep ffprobe_g as the output placeholder used by client recipes. Library-only
# builds can configure more libraries than they actually build.
CLIENT_RULE = """\
missing_libs := $(filter-out $(wildcard $(FF_DEP_LIBS)),$(FF_DEP_LIBS))
omit_flags := $(patsubst lib%,-l%,$(basename $(notdir $(missing_libs))))
.PHONY: vive-client
vive-client:
\t$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) -o ffprobe_g $(filter-out $(omit_flags),$(FF_EXTRALIBS)) $(EXTRALIBS-ffprobe))
"""


def client_link(build):
    header = (build / "libavutil/ffversion.h").read_text()
    version = next(line.split()[2] for line in header.splitlines() if line.startswith("#define FFMPEG_VERSION "))
    if version != '"8.1.1"':
        raise ValueError(f"expected the pinned FFmpeg 8.1.1 build, found {version}")
    lines = subprocess.check_output(["make", "-sn", "-f", "Makefile", "-f", "-", "V=1", "vive-client"],
                                    cwd=build, input=CLIENT_RULE, text=True).splitlines()
    link, = [shlex.split(line) for line in lines if " -o ffprobe_g " in line]
    return link


def compare_clients(client, stock, vive):
    """Compare a device's public transcript before running its extended probes."""
    with tempfile.TemporaryDirectory() as tmp:
        original, candidate = Path(tmp) / "stock", Path(tmp) / "vive"
        client(stock, original)
        client(vive, candidate)
        expected = subprocess.check_output([original, "paired"], text=True)
        actual = subprocess.check_output([candidate, "paired"], text=True)
        if expected != actual:
            import difflib
            raise AssertionError("".join(difflib.unified_diff(
                expected.splitlines(True), actual.splitlines(True), "stock", "vive")))
        print(actual, end="")
        subprocess.run([candidate, "extended"], check=True)


def make_command(build, target, *opts):
    lines = subprocess.check_output(["make","-s","-n",*opts,"V=1",target],cwd=build,text=True).splitlines()
    cmd, = [shlex.split(line) for line in lines if f" -o {target} " in line]
    return cmd


def compile_command(build, source):
    config = (build / "ffbuild/config.mak").read_text().splitlines()
    prefix = next(line.removeprefix("SRC_PATH=") for line in config if line.startswith("SRC_PATH="))
    command = make_command(build, str(Path(source).with_suffix(".o")), "-W", str(Path(prefix) / source))
    # The recipe may spell the compiler input through the build's src symlink.
    actual = next(arg for arg in command if arg == source or arg.endswith("/" + source))
    return command, actual
