"""Trace the checked exports used by one registered, nonlinear-phase sinc graph."""
import argparse
import json
from pathlib import Path
import re
import shlex
import subprocess

from .build import HERE, ROOTS
from .check import graph, matched


def trace(build, output):
    linkdir = build.parent / "link"
    dry = subprocess.check_output(["make", "-sn", "V=1", "-W", "fftools/ffmpeg.o", "ffmpeg_g"],
                                  cwd=build, text=True)
    command = next(shlex.split(line) for line in dry.splitlines() if "-o ffmpeg_g " in line)
    cc = command[0]
    runtime = HERE.parents[3] / "core/runtime"
    names = [root for roots in ROOTS.values() for root in roots]
    output.mkdir(parents=True, exist_ok=True)
    objects = []
    for i, name in enumerate(names):
        unit = output / (name + ".c")
        original = (linkdir / unit.name).read_text()
        # Add an entry counter to the generated export in the diagnostic link.
        # All caller code, provider code and target-specific compile flags stay
        # the same as in the candidate that produced the reference PCM.
        text, occurrences = re.subn(r"(?m)^bool vive_" + name + r"\([^\n]+\) \{",
                                    lambda m: m[0] + f"\n  sinc_trace_entry({i});", original)
        if occurrences != 1:
            raise ValueError(f"{name}: expected one generated export, found {occurrences}")
        unit.write_text("extern void sinc_trace_entry(unsigned);\n" + text)
        obj = unit.with_suffix(".o")
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-fno-math-errno", "-fno-signed-zeros",
                        "-I", runtime, "-include", linkdir / "sinc_source.h", "-c", unit, "-o", obj], check=True)
        objects.append(str(obj))
    summary = output / "calls.c"
    summary.write_text('#include <stdio.h>\n#include <stdatomic.h>\n'
                       + f'static _Atomic unsigned calls[{len(names)}];\n'
                       + 'void sinc_trace_entry(unsigned i) { atomic_fetch_add(&calls[i], 1); }\n'
                       + '__attribute__((destructor)) static void totals(void) {\n'
                       + ''.join(f'  fprintf(stderr, "vive_{n} %u\\n", atomic_load(&calls[{i}]));\n'
                                 for i, n in enumerate(names)) + '}\n')
    obj = summary.with_suffix(".o")
    subprocess.run([cc, "-std=c11", "-O2", "-c", summary, "-o", obj], check=True)
    objects.append(str(obj))
    traced = output / "ffmpeg-sinc-traced"
    command[command.index("-o") + 1] = str(traced)
    idx = command.index("-lvive_sinc_source")
    command[idx:idx + 1] = objects
    subprocess.run(command, cwd=build, check=True)
    options = "r=32000:hp=1125:lp=7125:hptaps=61:lptaps=32:phase=73.25:n=7"
    reference, instrumented = (graph(binary, options) for binary in (build / "ffmpeg", traced))
    if reference.returncode or instrumented.returncode:
        raise RuntimeError((reference.stderr + instrumented.stderr).decode())
    matched(reference.stdout, instrumented.stdout, "traced registered graph")
    counts = {name.decode(): int(count) for name, count in
              re.findall(rb"^(vive_sinc\w+) (\d+)$", instrumented.stderr, re.M)}
    if set(counts) != {"vive_" + name for name in names} or not all(counts.values()):
        raise AssertionError(f"incomplete registered call trace: {counts}")
    receipt = {"options": options, "pcm_bytes": len(instrumented.stdout), "calls": counts}
    (output / "calls.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    trace(args.build.resolve(), args.output.resolve())
