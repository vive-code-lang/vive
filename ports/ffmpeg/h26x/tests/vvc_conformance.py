"""Rewrite complete VVC streams and decode them against FFmpeg's maintained FATE references."""
from pathlib import Path
import shlex
import subprocess

from h26x.vvc_parser.check import fate_targets


def streams(root):
    return sorted([*(root / "vvc").glob("*.bit"), *(root / "vvc").glob("*.vvc"),
                   *(root / "vvc-conformance").glob("*.bit")])


def rewrite(native, checked, samples, destination):
    completed = size = 0
    sources = streams(samples)
    for source in sources:
        args = ["-nostdin", "-v", "error", "-xerror", "-f", "vvc", "-i", source, "-map", "0:v:0",
                "-c:v", "copy", "-bsf:v", "vvc_metadata=aud=insert", "-f", "vvc", "pipe:1"]
        a, b = (subprocess.run([build / "ffmpeg", *args], capture_output=True) for build in (native, checked))
        if (a.returncode, a.stdout) != (b.returncode, b.stdout):
            raise ValueError(f"{source.name}: native and Surface VVC metadata rewrites differ")
        if not b.returncode and b.stdout:
            target = destination / source.relative_to(samples)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(b.stdout)
            completed += 1
            size += len(b.stdout)
    print(f"{completed}/{len(sources)} complete VVC metadata rewrites, {size:,} output bytes match")


def decoded_references(build, samples, work, *, threads=None):
    source = build / "src"
    reports = work / "tests/data/fate"
    reports.mkdir(parents=True, exist_ok=True)
    passed = 0
    for name, options in fate_targets(source, samples):
        if threads is not None:
            options = ["-threads", str(threads), *options]
        subprocess.run([source / "tests/fate-run.sh", "fate-" + name, samples, "", build,
                        shlex.join(["framecrc", *map(str, options)])], cwd=work, check=True)
        if (reports / (name + ".rep")).read_text().split(":")[:2] != [name, "0"]:
            raise ValueError(f"{name}: missing or unsuccessful FATE report")
        passed += 1
    workers = f" with {threads} decoder threads" if threads is not None else ""
    print(f"{passed} VVC decoder FATE references passed{workers}")
