"""Build the checked client once, then replay only the recode compile and final link for C."""
import argparse
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from authoring.encode.build_control import cmp, script


def build(source, native, ffmpeg, candidate, work, cc, diagnostic, sanitize):
    work.mkdir(parents=True, exist_ok=False)
    out, other = work / "build", work / "vive"
    compiler = shutil.which(cc)
    log = work / "compiler-commands.nul"
    recorder = script(work / "record-cc", f"""printf '%s\\0' "$PWD" "$@" >> {shlex.quote(str(log))}
printf '\\0' >> {shlex.quote(str(log))}
exec {shlex.quote(compiler)} "$@"
""")
    args = [sys.executable, source / "ports/ffmpeg/build.py", "--native-c", native, "--ffmpeg-build", ffmpeg,
            "--cc", recorder, "--out", out]
    if diagnostic:
        args += ["--recode-test-hooks", "--remux-test-hooks"]
    if sanitize:
        args.append("--sanitize")
    env = {**os.environ, "ZERO_AR_DATE": "1"}
    with (work / "checked-build.log").open("wb") as stream:
        subprocess.run(args, stdout=stream, stderr=subprocess.STDOUT, env=env, check=True)
    out.rename(other)
    # The replay retains all native objects and archives, even for ASan where the
    # path of the scheduler translation unit can be embedded in the object.
    shutil.copytree(other, out)
    name = "recode_mpeg4"
    shutil.copyfile(candidate, out / (name + ".c"))
    calls = [call.decode().split("\0") for call in log.read_bytes().rstrip(b"\0").split(b"\0\0")]
    compile_call, = (c for c in calls if str(out / (name + ".c")) in c and "-c" in c)
    link_call, = (c for c in calls if str(out / "vive-ffmpeg") in c and "-c" not in c)
    with (work / "c-build.log").open("wb") as stream:
        for cwd, *argv in (compile_call, link_call):
            subprocess.run([compiler, *argv], cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT, check=True)
    result = work / "c"
    out.rename(result)
    retained = sorted(p.name for p in other.iterdir() if p.suffix in (".c", ".o", ".a")
                      and p.name not in (name + ".c", name + ".o"))
    differences = [p for p in retained if not cmp(other / p, result / p)]
    assert not differences and cmp(candidate, result / (name + ".c"))
    assert not cmp(other / (name + ".o"), result / (name + ".o"))
    arm = ("diagnostic" if diagnostic else "public") + ("-sanitized" if sanitize else "")
    producer = source / arm / "vive-ffmpeg"
    report = {"arm": arm, "compiler": subprocess.check_output([compiler, "--version"], text=True).splitlines()[0],
              "builder_argv": list(map(str, args)), "checked_compiler_invocations": len(calls),
              "replayed_compiler_invocations": 2, "identical_compile_cwd_argv": compile_call,
              "identical_link_cwd_argv": link_call, "identical_shared_sources": [p for p in retained if p.endswith(".c")],
              "identical_shared_objects": [p for p in retained if p.endswith(".o")],
              "identical_shared_archives": [p for p in retained if p.endswith(".a")],
              "differing_shared_files": differences, "scheduler_objects_differ": True,
              "checked_binary_equal_to_release": cmp(producer, other / "vive-ffmpeg") if producer.exists() else None}
    (work / "build.json").write_text(json.dumps(report, indent=2) + "\n")
    print(work / "build.json")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("source-root", "native-c", "ffmpeg-build", "work"):
        p.add_argument("--" + key, type=Path, required=True)
    p.add_argument("--candidate", type=Path, default=Path(__file__).with_name("serial.c"))
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--diagnostic", action="store_true")
    p.add_argument("--sanitize", action="store_true")
    a = p.parse_args()
    build(a.source_root.resolve(), a.native_c.resolve(), a.ffmpeg_build.resolve(), a.candidate.resolve(),
          a.work.resolve(), a.cc, a.diagnostic, a.sanitize)
