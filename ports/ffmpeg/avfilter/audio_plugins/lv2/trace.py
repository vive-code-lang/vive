"""Count checked root entries in a registered source, command and effect graph."""
import argparse
import json
import os
from pathlib import Path
import re
import shlex
import subprocess

from .build import HERE, ROOTS
from .check import Case, checked_pair, render
from .fixture import build_bundle


def trace(build, work, cc):
    work.mkdir(exist_ok=True, parents=True)
    linkdir = build.parent / "link"
    root_names = [name for group in ROOTS.values() for name in group]
    objects = []
    for name in root_names:
        unit = linkdir / (name + ".c")
        obj = work / (name + ".o")
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-finstrument-functions",
                        "-I", HERE.parents[4] / "core/runtime", "-include", linkdir / "lv2_host.h",
                        "-c", unit, "-o", obj], check=True)
        objects.append(str(obj))

    # The checked archive alone is instrumented. Record public entries even
    # when the compiler inlines private procedures into those entries.
    declarations = "".join(f"    (const void *)vive_{name},\n" for name in root_names)
    reports = "".join(f'    fprintf(stderr, "LV2-ENTRY {name} %u\\n", atomic_load(&counts[{i}]));\n'
                      for i, name in enumerate(root_names))
    source = work / "trace.c"
    source.write_text('#include "lv2_host.h"\n#include <stdatomic.h>\n#include <stdio.h>\n'
                      + 'static const void *const entries[] = {\n' + declarations + '};\n'
                      + f'static _Atomic unsigned counts[{len(root_names)}];\n'
                      + 'void __cyg_profile_func_enter(void *callee, void *caller) {\n'
                      + '    for (size_t i=0; i<sizeof(entries)/sizeof(entries[0]); i++)\n'
                      + '        if (entries[i]==callee) atomic_fetch_add(&counts[i], 1);\n}\n'
                      + 'void __cyg_profile_func_exit(void *callee, void *caller) {}\n'
                      + '__attribute__((destructor)) static void report(void) {\n' + reports + '}\n')
    obj = source.with_suffix(".o")
    subprocess.run([cc, "-std=c11", "-O2", "-I", linkdir, "-c", source, "-o", obj], check=True)
    objects.append(str(obj))
    dry = subprocess.check_output(["make", "-sn", "V=1", "-W", "fftools/ffmpeg.o", "ffmpeg_g"],
                                  cwd=build, text=True)
    link = next(shlex.split(line) for line in dry.splitlines() if "-o ffmpeg_g " in line)
    instrumented = work / "ffmpeg"
    link[link.index("-o") + 1] = str(instrumented)
    i = link.index("-lvive_lv2_host")
    link[i:i + 1] = objects
    subprocess.run(link, cwd=build, check=True)

    bundles = build_bundle(work / "bundles", cc)
    source = r"lv2@gen=p='urn\:vive\:lv2\:source':n=13:s=1024:d=0.05"
    effect = r"lv2@fx=p='urn\:vive\:lv2\:stereo':c=gain=0.5"
    graph = source + ",asendcmd=c='0.01 lv2@fx gain 2'," + effect + "[out]"
    case = Case("active-roots", "source", 0, 2, 0)
    baseline, observed = [render(exe, case, work, bundles, graph_text=graph) for exe in
                          (build / "ffmpeg", instrumented)]
    a, ta = baseline
    b, tb = observed
    if a.returncode or b.returncode:
        raise RuntimeError((a.stderr + b.stderr).decode())
    checked_pair(a.stdout, b.stdout, "instrumented PCM")
    checked_pair(ta, tb, "instrumented plugin callbacks")
    counts = {name.decode(): int(count) for name, count in
              re.findall(rb"^LV2-ENTRY (\w+) (\d+)$", b.stderr, re.M)}
    if set(counts) != set(root_names) or not all(counts.values()):
        raise AssertionError(f"incomplete registered trace: {counts}")
    receipt = {"graph": graph, "pcm_bytes": len(b.stdout), "calls": counts}
    (work / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    args = parser.parse_args()
    trace(args.build.resolve(), args.work.resolve(), args.cc)
