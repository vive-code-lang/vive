"""Compile the actual recode launcher with isolated native lifetime callbacks."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[3]
ROOT = PORT.parents[1]
sys.path.insert(0, str(PORT / "upstream"))
from avclient import client_link


def check(ffmpeg, cc, sanitizer, revision, receipt=None):
    with TemporaryDirectory(prefix="vive-recode-swap-") as tmpdir:
        tmp = Path(tmpdir)
        commands = []
        paths = [(str(ffmpeg), "$FFMPEG_BUILD"), (str(tmp), "$AUDIT_WORK"), (str(ROOT), "$VIVE_ROOT")]

        def portable(value):
            value = str(value)
            for path, token in paths:
                value = value.replace(path, token)
            return value

        def run(args, cwd=None):
            result = subprocess.run(args, cwd=cwd, capture_output=True, text=True, timeout=45)
            if receipt:
                commands.append({"argv": [portable(a) for a in args], "cwd": portable(cwd or Path.cwd()),
                                 "exit": result.returncode, "stdout": portable(result.stdout),
                                 "stderr": portable(result.stderr)})
            if result.returncode:
                raise RuntimeError(f"{args!r} exited {result.returncode}\n{result.stdout}\n{result.stderr}")
            return result.stdout

        source = PORT / "recode/parallel.c"
        if revision:
            # These three files completely identify the product code under test.
            for name in ("recode/parallel.c", "recode/parallel.h", "encode/native.h"):
                dest = tmp / name
                dest.parent.mkdir(exist_ok=True)
                relative = (PORT / name).relative_to(ROOT)
                dest.write_bytes(subprocess.check_output(["git", "show", f"{revision}:{relative}"], cwd=ROOT))
            source = tmp / "recode/parallel.c"

        link = client_link(ffmpeg)
        if cc:
            link[0] = cc
        flags = ["-std=c11", "-O2", "-pthread", "-DVIVE_RECODE_TESTS", "-I" + str(ffmpeg),
                 "-I" + str((ffmpeg / "src").resolve()), "-I" + str(source.parent)]
        if sanitizer == "address":
            flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
        if sanitizer == "thread":
            flags += ["-fsanitize=thread", "-fno-omit-frame-pointer"]
        obj = tmp / "parallel.o"
        run([link[0], *flags, "-Dfprintf=audit_trace", "-Dpthread_join=audit_join", "-c", source, "-o", obj])
        exe = tmp / "audit"
        i = link.index("ffprobe_g")
        link[i:i+1] = [exe, *flags, HERE / "audit.c", obj]
        run(link, cwd=ffmpeg)
        output = run([exe])
        if receipt:
            receipt.write_text(json.dumps({"revision": revision, "sanitizer": sanitizer,
                                           "commands": commands}, indent=2) + "\n")
        return output


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ffmpeg-build", type=Path, required=True)
    parser.add_argument("--revision", help="load the launcher and its two headers from this local Git revision")
    parser.add_argument("--receipt", type=Path, help="record normalized invocation argv/status/stdout/stderr")
    parser.add_argument("--cc", default=os.environ.get("CC"))
    parser.add_argument("--sanitizer", choices=("address", "thread", "none"), default="address")
    args = parser.parse_args()
    print(check(args.ffmpeg_build.resolve(), args.cc, args.sanitizer, args.revision, args.receipt), end="")
