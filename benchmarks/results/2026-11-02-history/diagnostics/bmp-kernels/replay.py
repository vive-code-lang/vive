#!/usr/bin/env python3
"""Compare word loads/stores and a restored disjoint copy on the original BMP case inputs."""
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import argparse
import csv
import gzip
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "ffmpeg-folded-copy"))
import replay as placement


def packed_words(source, load, store):
    for name, little in (("vv_p_1", True), ("vv_p_3", False)):
        start = re.search(r"^static inline bool " + name + r"\([^\n]+\) \{", source, re.M).end()
        end = source.index("\n}\n", start)
        body = source[start:end]
        if load:
            swap_on = "__ORDER_BIG_ENDIAN__" if little else "__ORDER_LITTLE_ENDIAN__"
            body, count = re.subn(r"^L9:.*?(?=^L26:)", f"""L9: {{
  uint32_t word;
  (memcpy)(&word, a0.data + s6, sizeof word);
#if __BYTE_ORDER__ == {swap_on}
  word = __builtin_bswap32(word);
#endif
  s8 = word; s6 += 4; goto L26;
}}
""", body, flags=re.M | re.S)
            assert count == 1
        if store:
            body, count = re.subn(r"^L28:.*?(?=^L45:)", """L28: {
  uint32_t word = (uint32_t)s8;
#if __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
  word = __builtin_bswap32(word);
#endif
  (memcpy)(a1.data + s7, &word, sizeof word);
  s7 += 4; goto L8;
}
""", body, flags=re.M | re.S)
            assert count == 1
        source = source[:start] + body + source[end:]
    return source


def measure(product, case, directory, calls, smoke):
    directory.mkdir(parents=True, exist_ok=True)
    kernel, shape = case["kernel"], case["shape"]
    native = Path(product["driver"]).parent
    inputs = Path(product["inputs"])
    commands = json.loads((native / "commands.json").read_text())
    after = (inputs / "after.c").read_text()
    changes = ({"word-load": packed_words(after, True, False),
                "word-store": packed_words(after, False, True),
                "word-both": packed_words(after, True, True)} if kernel == "video_bmp_palette" else
               {"copy": placement.restore_copy((inputs / "before.c").read_text(), after)})
    objects = {arm: native / (arm + ".o") for arm in ("before", "after")}
    compile_c = next(cmd for cmd in commands if cmd[-1] == str(native / "after.o") and "-c" in cmd)
    for arm, source in changes.items():
        unit = directory / (arm + ".c")
        unit.write_text(source)
        obj = directory / (arm + ".o")
        cmd = compile_c.copy()
        cmd[cmd.index("-c") + 1], cmd[-1] = str(unit), str(obj)
        subprocess.run(cmd, check=True)
        objects[arm] = obj
    for arm in ("cpp", "rust"):
        renamed = directory / (arm + ".o")
        subprocess.run(["objcopy", "--redefine-sym", f"{arm}_{kernel}=vive_bench_{kernel}",
                        native / (arm + ".o"), renamed], check=True)
        objects[arm] = renamed
    placement.link_variants(compile_c[0], objects, directory)
    cmd = next(cmd.copy() for cmd in commands if cmd[-1] == product["driver"])
    main = next(i for i, arg in enumerate(cmd) if arg.endswith("/driver.cpp"))
    cmd[main] = str(placement.HERE / "workload.cpp")
    cmd.insert(1, "-DVIVE_PLACEMENT_ARMS=" + ",".join(json.dumps(arm) for arm in objects))
    cmd[-1] = str(directory / "driver")
    subprocess.run(cmd, check=True)
    for arm, obj in objects.items():
        with (directory / (arm + ".asm")).open("w") as dst:
            subprocess.run(["objdump", "-d", "-M", "intel", "--disassemble=vive_bench_" + kernel, obj],
                           stdout=dst, check=True)
    args = [cmd[-1], str(directory), kernel, shape, str(calls)]
    raw = subprocess.check_output(args + (["--smoke"] if smoke else []), cwd=inputs, text=True)
    rows = list(csv.DictReader(raw.splitlines(), fieldnames=placement.COLUMNS, delimiter="\t"))
    blocks = {}
    for row in rows:
        key = (int(row["entry_offset"]), int(row["block"]))
        blocks.setdefault(key, {})[row["arm"]] = row
    for group in blocks.values():
        assert len({x["checksum"] for x in group.values()}) == 1
    observations = []
    for offset in placement.OFFSETS:
        groups = [g for (at, _), g in blocks.items() if at == offset]
        observations.append({"entry_offset":offset, "blocks":len(groups),
            "ns_per_call":{a:median(int(g[a]["nanoseconds"]) / calls for g in groups) for a in objects},
            "paired_vs_pre":{a:median(int(g[a]["nanoseconds"]) / int(g["before"]["nanoseconds"])
                                     for g in groups) for a in objects},
            "paired_vs_cpp":{a:median(int(g[a]["nanoseconds"]) / int(g["cpp"]["nanoseconds"])
                                     for g in groups) for a in objects}})
    return rows, observations


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--built", type=Path, required=True, help="Linux four-arm bench check output")
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--cpu", type=int)
    p.add_argument("--smoke", action="store_true")
    args = p.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    build = json.loads((args.built / "build.json").read_text())
    rows, summary = [], {}
    for case in build["cases"]:
        calls = {"bmp-pal8-256":131072, "bmp-bgr24-641x8":8192}.get(case["name"])
        if calls is None:
            continue
        raw, observations = measure(build["products"][case["kernel"]], case,
                                    args.output / case["kernel"], 32 if args.smoke else calls, args.smoke)
        rows.extend(raw)
        summary[case["name"]] = observations
    if not summary:
        p.error("the supplied build has no BMP palette or padded-row cases")
    with gzip.open(args.output / "samples.tsv.gz", "wt") as f:
        writer = csv.DictWriter(f, fieldnames=placement.COLUMNS, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    (args.output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps({"samples":len(rows), "kernels":list(summary)}))


if __name__ == "__main__":
    main()
