"""Measure which native call boundaries cost time in the separate-package readers."""
import argparse
from itertools import combinations
import json
import os
from pathlib import Path
import platform
import random
import re
import shutil
from statistics import median
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from benchmarks.studies.core.compiler_exports.packages import FIXTURE, READERS, ROOT, whole_library

HERE = Path(__file__).resolve().parent
RANKER = ROOT/"ports/defradb/index_ranker/rank.vive"


def package_builds(cc, project, work):
    libraries = {}
    for arm, flags in (("separate", []), ("thin", ["--thinlto"])):
        library = work/(arm+".so")
        subprocess.run([ROOT/"vive", "package", "build", project, "--cc", cc, "--cache", work/"cache",
                        "--emit-dir", work/arm, "-o", library, *flags], stdout=subprocess.DEVNULL, check=True)
        libraries[arm] = library
    return libraries


def value_inputs(units, imports):
    # The emitted worker adapter dereferences exactly its retained inputs. Change
    # the types at both ends of those edges without introducing another function.
    result = units.copy()
    load = re.compile(r"\*\(\((\w+) \*\)a(\d+)\)")
    for symbol in set().union(*imports.values()):
        worker = re.search(rf"^int {symbol}\((.+)\) \{{\n  return (.+);\n\}}", result[symbol], re.M)
        formals = worker[1].split(", ")
        types = ["struct vive_row *const *", *(["void *"] * (len(formals) - 1))]
        for ty, slot in load.findall(worker[2]):
            i = int(slot) + 1
            formals[i], types[i] = f"{ty} a{slot}", ty
        body = load.sub(r"a\2", worker[2])
        definition = f"int {symbol}({', '.join(formals)}) {{\n  return {body};\n}}"
        result[symbol] = result[symbol].replace(worker[0], definition)
        for caller, callees in imports.items():
            if symbol in callees:
                src = re.sub(rf"^extern int {symbol}\(.+?\);", f"extern int {symbol}({', '.join(types)});",
                             result[caller], flags=re.M)
                result[caller] = re.sub(rf"return {symbol}\(.+?\);",
                                        lambda call: call[0].replace("(void *)&a", "a"), src)
    return result


def object_inputs(work, hosts):
    emitted = work/"separate"
    symbols = json.loads((emitted/"units.json").read_text())
    units = {sym: (emitted/f"{i}.c").read_text() for i, sym in enumerate(symbols)}
    imports = {sym: set(re.findall(r"^extern int (\w+)\(", src, re.M)) for sym, src in units.items()}
    exports = work/"exports"
    if sys.platform == "darwin":
        exports.write_text("".join("_"+s+"\n" for s in hosts))
        flags = ["-Wl,-dead_strip", "-Xlinker", "-exported_symbols_list", "-Xlinker", exports]
    else:
        exports.write_text("{ global: " + " ".join(s+";" for s in hosts) + " local: *; };\n")
        flags = ["-Wl,--version-script="+str(exports)]
    return units, imports, flags


def build_groups(cc, work, name, units, edges, link_flags):
    groups = {sym: frozenset([sym]) for sym in units}
    for caller, callee in edges:
        joined = groups[caller] | groups[callee]
        for sym in joined:
            groups[sym] = joined
    folder = work/name
    folder.mkdir(exist_ok=True)
    sources = []
    for i, group in enumerate(dict.fromkeys(groups.values())):
        # The emitter numbers private worker names from zero in each original C unit.
        parts = [re.sub(r"\bvv_p_(\d+)", rf"vv_u{j}_p_\1", source)
                 for j, (sym, source) in enumerate(units.items()) if sym in group]
        path = folder/f"{i}.c"
        path.write_text("\n".join(parts))
        sources.append(path)
    library = work/(name+".so")
    subprocess.run([cc, "-O3", "-std=c11", "-fPIC", "-I", ROOT/"core/runtime", "-shared",
                    *link_flags, *sources, "-o", library], check=True)
    return library


def reader_builds(cc, work):
    libs = package_builds(cc, FIXTURE/"application", work)
    libs["monolithic"] = whole_library(cc, work)
    units, imports, link_flags = object_inputs(work, READERS.values())
    direct, = imports["vive_direct_read"]
    guarded, = imports["vive_guarded_read"]
    copy, = imports[guarded]
    read, = imports[direct] - {copy}
    boundaries = {"entry": [(host, callee) for host in READERS.values() for callee in imports[host]],
                  "read": [(direct, read)], "copy": [(direct, copy), (guarded, copy)]}
    for n in range(1, len(boundaries)+1):
        for selected in combinations(boundaries, n):
            name = "+".join(selected)
            edges = [edge for boundary in selected for edge in boundaries[boundary]]
            libs[name] = build_groups(cc, work, name, units, edges, link_flags)

    libs["by-value"] = build_groups(cc, work, "by-value", value_inputs(units, imports), [], link_flags)
    return libs


def ranker_builds(cc, work):
    work.mkdir(exist_ok=True)
    shutil.copyfile(RANKER, work/"rank.vive")
    (work/"vive.toml").write_text('[package]\nname="ranker"\nversion="1"\nsources=["rank.vive"]\n'
                                  '[exports]\nrank_select="vive_rank_select"\n')
    libs = package_builds(cc, work, work)
    libs["monolithic"] = whole_library(cc, work, [RANKER], {"rank_select": "vive_rank_select"})
    units, imports, flags = object_inputs(work, ["vive_rank_select"])
    edges = [(k, v) for k, callees in imports.items() for v in callees]
    libs["by-value"] = build_groups(cc, work, "by-value", value_inputs(units, imports), [], flags)
    libs["joined"] = build_groups(cc, work, "joined", units, edges, flags)
    # Only the host symbol is exported. Tell the C compiler that these workers
    # are local, while it can still see all of their callers.
    local = {k: re.sub(r"^(?:extern )?int (vive_pkg_)", r"static int \1", src, flags=re.M)
             for k, src in units.items()}
    libs["local"] = build_groups(cc, work, "local", local, edges, flags)
    return libs


def disassemble(library):
    tool = ["otool", "-tvV"] if sys.platform == "darwin" else ["objdump", "-d"]
    with library.with_suffix(".asm").open("w") as out:
        subprocess.run([*tool, library.name], cwd=library.parent, stdout=out, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", required=True, type=Path)
    parser.add_argument("--blocks", type=int, default=7, help="paired blocks per seed")
    parser.add_argument("--seeds", type=int, nargs="+", default=[17, 53])
    parser.add_argument("--calls", type=int, default=4000000, help="reads per sample")
    parser.add_argument("--decisions", type=int, default=60000, help="ranker decisions per sample")
    args = parser.parse_args()
    cc, cxx = os.getenv("CC", "clang"), os.getenv("CXX", "clang++")
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    readers = reader_builds(cc, work)
    rankers = ranker_builds(cc, work/"ranker")
    for lib in [*readers.values(), *rankers.values()]:
        disassemble(lib)
    dl = [] if sys.platform == "darwin" else ["-ldl"]
    clock = work/"read-clock"
    subprocess.run([cc, "-O3", HERE/"package_calls.c", *dl, "-o", clock], check=True)
    native = ROOT/"benchmarks/native"
    rank_clock = work/"rank-clock"
    subprocess.run([cxx, "-O3", "-std=c++17", "-I", native, native/"driver.cpp", HERE/"package_ranker.cpp",
                    *dl, "-o", rank_clock], check=True)
    samples = []
    for seed in args.seeds:
        rng = random.Random(seed)
        for block in range(args.blocks):
            pairs = [(sym, arm) for sym in READERS.values() for arm in readers]
            rng.shuffle(pairs)
            calls = [arg for sym, arm in pairs for arg in (readers[arm], sym, str(args.calls))]
            times = subprocess.check_output([clock, *calls], text=True).splitlines()
            for (sym, arm), ns in zip(pairs, times, strict=True):
                samples.append(dict(seed=seed, block=block, workload=sym, arm=arm, ns=float(ns)))
            ranks = [(shape, arm) for shape in ("2", "16") for arm in rankers]
            rng.shuffle(ranks)
            for shape, arm in ranks:
                ticks, witness = subprocess.check_output([rank_clock, shape, rankers[arm], "vive_rank_select",
                                                          str(args.decisions), str(seed)], text=True).split()
                samples.append(dict(seed=seed, block=block, workload="rank-"+shape, arm=arm,
                                    ns=int(ticks)/args.decisions, checksum=int(witness)))
    result = dict(source_revision=subprocess.check_output(["git", "-C", ROOT, "rev-parse", "HEAD"], text=True).strip(),
                  platform=platform.platform(), cc=subprocess.check_output([cc, "--version"], text=True).splitlines()[0],
                  cxx=subprocess.check_output([cxx, "--version"], text=True).splitlines()[0],
                  deployment_target=os.getenv("MACOSX_DEPLOYMENT_TARGET"), calls=args.calls, decisions=args.decisions,
                  blocks=args.blocks, seeds=args.seeds, samples=samples)
    (work/"samples.json").write_text(json.dumps(result, indent=2)+"\n")
    for workload in dict.fromkeys(r["workload"] for r in samples):
        times = {}
        for r in samples:
            if r["workload"] == workload:
                times.setdefault(r["arm"], []).append(r["ns"])
        print(workload, {arm: round(median(t), 3) for arm, t in sorted(times.items())})


if __name__ == "__main__":
    main()
