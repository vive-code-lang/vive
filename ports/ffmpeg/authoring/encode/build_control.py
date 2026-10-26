"""Build a matched pair with the production builder, substituting only the MPEG-4 scheduler export."""
import argparse
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys


def script(path, body):
    path.write_text("#!/bin/sh\n" + body)
    path.chmod(0o755)
    return path


def cmp(left, right):
    return subprocess.run(["cmp", "-s", left, right]).returncode == 0


def build(root, native, ffmpeg, candidate, work, cc, diagnostic, sanitize):
    # Keep first failures and their intermediate files. Both builds use the very
    # same source and output paths, including the filenames recorded by UBSan.
    work.mkdir(parents=True, exist_ok=False)
    out = work / "build"
    port = root / "ports/ffmpeg"
    scheduler = port / "encode/driver.vive"
    substitute = script(work / "control-export", f"""if [ "$1" = export ] && [ "$2" = {shlex.quote(str(scheduler))} ] &&
   [ "$3" = encode_mpeg4 ] && [ "$4" = vive_encode_mpeg4 ]; then
    exec cat {shlex.quote(str(candidate))}
fi
exec {shlex.quote(str(native))} "$@"
""")
    compiler = script(work / "record-cc", f"""printf '%s\\0' "$@" >> "$VIVE_ENCODE_CC_LOG"
printf '\\0' >> "$VIVE_ENCODE_CC_LOG"
exec {shlex.quote(cc)} "$@"
""")
    settings = ["--ffmpeg-build", ffmpeg, "--out", out, "--cc", compiler]
    if diagnostic:
        settings += ["--encode-test-hooks", "--remux-test-hooks", "--transcode-test-hooks"]
    if sanitize:
        settings.append("--sanitize")
    report = {"diagnostic": diagnostic, "asan_ubsan": sanitize, "candidate": candidate.name,
              "compiler": subprocess.check_output([cc, "--version"], text=True).splitlines()[0], "builds": {}}
    for variant, exporter in (("vive", native), ("c", substitute)):
        log = work / f"{variant}-build.log"
        env = {**os.environ, "VIVE_ENCODE_CC_LOG": str(work / f"{variant}-cc.nul"), "ZERO_AR_DATE": "1"}
        with log.open("wb") as stream:
            result = subprocess.run([sys.executable, port / "build.py", "--native-c", exporter, *settings],
                                    env=env, stdout=stream, stderr=subprocess.STDOUT)
        report["builds"][variant] = {"exit": result.returncode, "log": log.name}
        if out.exists():
            out.rename(work / variant)
    if all(row["exit"] == 0 for row in report["builds"].values()):
        result = work / "c"
        other = work / "vive"
        paths = sorted(p.name for p in result.iterdir() if p.suffix in (".c", ".o", ".a"))
        assert paths == sorted(p.name for p in other.iterdir() if p.suffix in (".c", ".o", ".a"))
        assert cmp(result / "encode_mpeg4.c", candidate)
        shared = [p for p in paths if p not in ("encode_mpeg4.c", "encode_mpeg4.o")]
        different = [p for p in shared if not cmp(other / p, result / p)]
        calls = (work / "c-cc.nul").read_bytes().rstrip(b"\0").split(b"\0\0")
        scheduler_calls = [call.decode().split("\0") for call in calls if str(out / "encode_mpeg4.c").encode() in call]
        assert len(scheduler_calls) == 1, scheduler_calls
        flags = scheduler_calls[0][:scheduler_calls[0].index("-c")]
        report.update({"compiler_argv_lists_identical": cmp(work / "vive-cc.nul", work / "c-cc.nul"),
                       "compiler_invocations_per_variant": len(calls),
                       "scheduler_compile_flags": [arg.replace(str(root), "$SOURCE") for arg in flags],
                       "shared_generated_sources": [p for p in shared if p.endswith(".c")],
                       "shared_objects": [p for p in shared if p.endswith(".o")],
                       "shared_archives": [p for p in shared if p.endswith(".a")],
                       "differing_shared_files": different,
                       "scheduler_objects_differ": not cmp(other / "encode_mpeg4.o", result / "encode_mpeg4.o")})
    (work / "build.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", type=Path, required=True, help="unpacked application Git archive")
    parser.add_argument("--native-c", type=Path, required=True)
    parser.add_argument("--ffmpeg-build", type=Path, required=True)
    parser.add_argument("--candidate", type=Path, help="defaults to the archived original first.c")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--work", type=Path, required=True, help="new directory for this arm, including binaries and build logs")
    parser.add_argument("--diagnostic", action="store_true")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    root = args.source_root.resolve()
    candidate = (args.candidate or root / "ports/ffmpeg/authoring/encode/first.c").resolve()
    report = build(root, args.native_c.resolve(), args.ffmpeg_build.resolve(), candidate, args.work.resolve(),
                   shutil.which(args.cc) or args.cc, args.diagnostic, args.sanitize)
    print(args.work / "build.json")
    if (not report.get("compiler_argv_lists_identical") or report["differing_shared_files"]
            or not report["scheduler_objects_differ"]):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
