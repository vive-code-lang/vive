"""Build the original FFmpeg SDK and each original Vive application role."""
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from benchmarks.source_patches import patch_environment


def build_sdk(source, output, native_c, upstream, revision, profile, arm, jobs, report):
    command = [sys.executable, "-S", "-B", str(source / "ports/ffmpeg/upstream/media_build.py"),
               "--mode", arm, "--profile", "builtin" if profile == "builtin" else "checked", "--ffplay",
               "--archive", str(upstream), "--out", str(output), "--native-c", str(native_c),
               "--cc", "clang", "-j", str(jobs), "--vive-revision", revision, "--report", str(report)]
    if profile == "external":
        command.append("--libvpx")
    environment = {**os.environ, "PYTHONPATH": str(source / "ports"), "CC": "clang"}
    subprocess.run(command, cwd=source, env=patch_environment(output, environment), check=True)
    return {name: output / arm / name for name in ("ffmpeg", "ffprobe", "ffplay")}


def build_application(source, output, native_c, builtin, program):
    port = source / "ports/ffmpeg"
    flags = []
    if program in {"standalone-probe", "vp8-native", "standalone-mov", "mov-native"}:
        component = {"standalone-probe": "probe", "vp8-native": "vp8",
                     "standalone-mov": "mov", "mov-native": "mov"}[program]
        script = port / component / "build.py"
        executable = {"probe": "vive-ffprobe", "vp8": "vive-vp8", "mov": "vive-mov"}[component]
        if component == "vp8":
            flags = ["--cc", "clang"]
    else:
        script = port / "build.py"
        executable = "vive-ffmpeg"
        flags = ["--cc", "clang"]
        if "registered" in program:
            flags += ["--ffmpeg-build", str(builtin), "--parallel-recode"]
            if program.endswith("-diagnostic"):
                flags.append("--recode-test-hooks")
    cc = "cc" if program in {"standalone-probe", "standalone-mov"} else "clang"
    environment = {**os.environ, "PYTHONPATH": str(source / "ports"), "CC": cc}
    command = [sys.executable, "-S", "-B", str(script), "--out", str(output), "--native-c", str(native_c), *flags]
    subprocess.run(command, cwd=source, env=patch_environment(output, environment), check=True)
    return output / executable

