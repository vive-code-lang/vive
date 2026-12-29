# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay fixed paired cases with both workers at matched function offsets."""
import argparse
from bisect import bisect_right
from dataclasses import dataclass
import json
from pathlib import Path
import platform
import random
import re
import statistics
import subprocess
from tempfile import TemporaryDirectory

from .build import command
from .catalog import MODULE
from .measure import median_interval, orders


ROWS = ["lookup-u8-padded-native", "lookup-u16-padded-native", "opt-i32-f32-unaligned"]
CASES = {
    "Darwin": [f"btree-retain-region-{collection}-{action}"
               for collection in ("set", "map") for action in ("keep", "remove", "half")]
              + ["db-docid-v5-stored-journal", "db-docid-v5-stored-journal-native", "hash-map-owned-empty"],
    "Linux": ["core-record-root-partial-1-early", "mkv-packet-fifo", "opt-checked-byte-add-*", "h264-nal-plan-*"]
             + ["wrap-words-head-" + h for h in ("zero", "quarter", "half", "three-quarters")]
             + ["wrap-words-phase-" + p for p in ("fill", "rotate", "grow", "drain")],
}
MAC = platform.system() == "Darwin"
DECORATION = "_" if MAC else ""
LABEL = re.compile(r"^([A-Za-z_][\w.]*):", re.MULTILINE)
TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|(?<![\w.])[A-Za-z_][\w.]*')


def load(path):
    return json.loads(path.read_text())


def functions(path):
    text = command(["nm", "-n", path])
    return {name: int(value, 16) for value, name in re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+(\S+)", text, re.M)}


def backward_targets(path, symbols):
    """Within each function, record the targets of direct backward branches."""
    args = ["otool", "-tv"] if MAC else ["objdump", "-d", "--no-show-raw-insn"]
    starts = sorted(set(symbols.values()))
    targets = {s: set() for s in starts}
    branch = re.compile(r"\s*([0-9a-f]+):?\s+(?:j\w+|b(?:\.\w+)?|[ct]bn?z)\s+"
                        r"(?:[^<]*,\s*)?(?:0x)?([0-9a-f]+)\b")
    for line in command([*args, path]).splitlines():
        if m := branch.match(line):
            pc, dest = (int(v, 16) for v in m.groups())
            start = starts[bisect_right(starts, pc) - 1]
            if start <= dest < pc:
                targets[start].add(dest - start)
    return targets


def exports(path):
    defined, imported = set(), set()
    for line in command(["nm", "-g", path]).splitlines():
        *_, kind, symbol = line.split()
        (imported if kind.upper() == "U" else defined).add(symbol)
    return defined, imported


def text_bytes(path):
    if MAC:
        headers = command(["otool", "-l", path])
        m = re.search(r"sectname __text\s+segname __TEXT\s+addr (\S+)\s+size (\S+)\s+offset (\S+)", headers)
        address, size, start = map(lambda x: int(x, 0), m.groups())
    else:
        headers = command(["objdump", "-h", path])
        m = re.search(r"\s\.text\s+(\w+)\s+(\w+)\s+\w+\s+(\w+)", headers)
        size, address, start = (int(x, 16) for x in m.groups())
    return address, path.read_bytes()[start:start + size]


def relocatable(compiler, source, obj):
    path = obj.with_suffix(".s")
    path.write_text(source)
    command([*compiler, "-c", path, "-o", obj])
    return functions(obj)


def assembly_flags(cc_args):
    # LLVM tunes the default x86-64 C target as "generic". The standalone
    # assembler takes its tuning from -march, which affects alignment NOPs.
    plan = subprocess.run([*cc_args, "-###"], capture_output=True, text=True, check=True)
    flags = cc_args[:-4]
    if '"-target-cpu" "x86-64"' in plan.stderr:
        flags = [*flags, "-march=generic"]
    return flags


def variants(folder, arm, cc_args, entry, offsets):
    """Compile one set of instructions, then translate a fixed layout as a whole."""
    base = folder / (arm + ".o")
    source = folder / (arm + ".s")
    command([*cc_args[:-4], "-S", cc_args[-3], "-o", source])
    asm = source.read_text()
    text = functions(base)
    names = [s for s in LABEL.findall(asm) if s in text]
    anchor = names[0]

    def pad(before):
        return LABEL.sub(lambda m: before.get(m[1], "") + m[0], asm)

    # The template determines the first legal multiple of 128 for each function.
    cc = assembly_flags(cc_args)
    grid = relocatable(cc, pad(dict.fromkeys(names, ".p2align 7\n")), folder / ("grid-" + arm + ".o"))
    slots = {s: f".org {anchor}+{grid[s]-grid[anchor]}\n" for s in names[1:]}
    result, bodies = {}, []
    for offset in offsets:
        tag = f"place_{arm}_{offset}_"
        labels = {s: DECORATION + tag + s.removeprefix(DECORATION) for s in names}
        body = asm if offset == "natural" else pad({**slots, anchor: f".p2align 7\n.space {offset}\n"})
        obj = folder / (tag + ".o")
        addresses = relocatable(cc, TOKEN.sub(lambda m: labels.get(m[0], m[0]), body), obj)
        origin, data = text_bytes(obj)
        if offset == "natural":
            if data != text_bytes(base)[1]:
                raise ValueError(f"{folder.name}/{arm} natural object differs from the ordinary worker")
        else:
            bodies.append(data[addresses[labels[anchor]] - origin:])
        result[offset] = (obj, tag + entry, labels)
    if any(code != bodies[0] for code in bodies):
        raise ValueError(f"{arm} translated objects have different instructions")
    return result


def common_providers(folder):
    """Keep the workload's provider and its clock in the measured image."""
    providers = sorted(folder.glob("after-*.o"))
    for p in providers:
        if p.read_bytes() != p.with_name(p.name.replace("after-", "before-", 1)).read_bytes():
            raise ValueError(f"{p.name} differs across wheels")
    for arm in ("before", "after"):
        runtime, _ = exports(folder.parent / f"runtime-{arm}.o")
        imports = set.union(*(exports(p)[1] for p in [folder / f"{arm}.o", *providers]))
        if runtime & imports:
            raise ValueError(f"{folder.name} requires a separate {arm} runtime: {sorted(runtime & imports)}")
    return providers


@dataclass
class Image:
    inputs: Path
    library: Path
    driver: Path
    bindings: dict
    locations: dict


def images(product, offsets):
    folder = Path(product["driver"]).parent
    providers = common_providers(folder)
    args = {Path(cmd[-1]).name: cmd for cmd in load(folder / "commands.json")}
    driver = folder / "placement-driver"
    command([*args["workload.o"][:-4], MODULE / "placement_driver.cpp", folder / "workload.o",
             *([] if MAC else ["-ldl"]), "-o", driver])
    pieces = {arm: variants(folder, arm, args[arm + ".o"], product["arms"][arm]["symbol"], offsets)
              for arm in ("before", "after")}
    obj = [pieces[arm][offset][0] for offset in offsets for arm in pieces]
    bindings = {(arm, offset): p[1] for arm, variants_ in pieces.items() for offset, p in variants_.items()}
    flags = ["-dynamiclib", "-Wl,-no_deduplicate"] if MAC else ["-shared", "-Wl,-z,defs"]
    built = {}
    for order, files in (("forward", obj), ("reverse", obj[::-1])):
        library = folder / (order + (".dylib" if MAC else ".so"))
        command([args["after.o"][0], *flags, "-pthread", *files, *providers, "-o", library])
        symbols = functions(library)
        targets = backward_targets(library, symbols)
        locations = {}
        for arm, variants_ in pieces.items():
            for offset, (_, entry, labels) in variants_.items():
                at = symbols[DECORATION + entry]
                locations[entry] = {s: (symbols[label] - at, sorted(targets[symbols[label]]))
                                    for s, label in labels.items()}
        built[order] = Image(Path(product["inputs"]), library, driver, bindings, locations)
    return built


def replay(image, case, expected, offsets, seed):
    calls = expected["calls_per_sample"]
    keys = list(image.bindings)
    rng = random.Random(seed)
    arms = ["before", "after", "before_repeat", "after_repeat"]
    n = len(expected["samples"])
    by_offset = {o: iter(list(orders(arms, n, rng))) for o in offsets}
    blocks, requests = [], []
    for baseline, sequence in zip(expected["samples"], orders(offsets, n, rng), strict=True):
        block = {"seed": baseline["seed"], "order": sequence, "checksum": baseline["checksum"], "positions": {}}
        for offset in sequence:
            order = next(by_offset[offset])
            block["positions"][offset] = {"order": order, "ns": {}}
            for arm in order:
                index = keys.index((arm.removesuffix("_repeat"), offset))
                requests.append(f"{index} {calls} {block['seed']}\n")
        blocks.append(block)

    proc = subprocess.run([image.driver, image.library, case["shape"], *image.bindings.values()],
                          cwd=image.inputs, input="".join(requests), text=True, stdout=subprocess.PIPE, check=True)
    lines = iter(proc.stdout.splitlines())
    pointers = map(int, next(lines).split())
    addresses = {}
    for ((arm, offset), name), pointer in zip(image.bindings.items(), pointers, strict=True):
        locations = {}
        for label, (relative, targets) in image.locations[name].items():
            start = pointer + relative
            if offset != "natural" and start % 128 != int(offset):
                raise ValueError(f"{label} mapped at {start:#x}, expected {offset} mod 128")
            locations[label] = {"entry": start, "backward_targets": [start + t for t in targets]}
        addresses.setdefault(offset, {})[arm] = locations
    for block in blocks:
        for pos in block["positions"].values():
            for arm in pos["order"]:
                ns, check = map(int, next(lines).split())
                if check != block["checksum"] or ns <= 0:
                    raise ValueError(f"{case['name']} {arm} seed {block['seed']}: {check} vs {block['checksum']}, {ns} ns")
                pos["ns"][arm] = ns
    return {"addresses": addresses, "samples": blocks}


def estimate(values):
    median = statistics.median(values)
    bounds = median_interval(values)
    return f"{median:.4f}" + (f" [{bounds[0]:.4f}, {bounds[1]:.4f}]" if bounds else "")


def table(records, offsets):
    yield ["case", "seed", "link_order", "offset", "after/before", "before_repeat/before",
           "after_repeat/after", "before/before[0]", "after/after[0]"]
    for row in records:
        for offset in offsets:
            control, values = ([block["positions"][o]["ns"] for block in row["samples"]]
                               for o in ("0", offset))
            def duration(value, arm):
                return (value[arm] * value[arm + "_repeat"]) ** 0.5
            yield [row["case"], str(row["seed"]), row["link_order"], offset,
                   estimate([duration(v, "after") / duration(v, "before") for v in values]),
                   *(estimate([v[a + "_repeat"] / v[a] for v in values]) for a in ("before", "after")),
                   *(estimate([duration(v, a) / duration(c, a) for v, c in zip(values, control, strict=True)])
                     for a in ("before", "after"))]


def controlled(work, saved, out, seeds, offsets, *, selected=None):
    cases = load(saved / "after.json")["cases"]
    if selected is not None:
        cases = [case for case in cases if case["name"] in selected]
        missing = selected.difference(case["name"] for case in cases)
        if missing:
            raise ValueError("Placement cases outside paired study: " + ", ".join(sorted(missing)))
    kernels = {case["kernel"] for case in cases}
    build = load(work / "verification/build.json")
    workers, code = {}, {}
    for key, product in build["products"].items():
        if key not in kernels:
            continue
        workers[key] = images(product, offsets)
        before, after = (text_bytes(Path(product["arms"][a]["object"]))[1] for a in ("before", "after"))
        code[key] = {"before_bytes": len(before), "after_bytes": len(after), "same_object_text": before == after}
    records, ordinary = [], []
    for i, seed in enumerate(seeds):
        cohort = load(saved / f"seed-{seed}.json")
        ordinary.append({k: cohort[k] for k in ("seed", "host", "toolchains", "compilers", "runner_revision",
                                                "sample_ms", "results")})
        if selected is not None:
            ordinary[-1]["results"] = {case["name"]: cohort["results"][case["name"]] for case in cases}
        for case in cases:
            name = case["name"]
            expected = cohort["results"][name]
            both = list(workers[case["kernel"]].items())
            for order, image in (both if i % 2 == 0 else reversed(both)):
                rec = replay(image, case, expected, offsets, seed)
                records.append(dict(rec, seed=seed, case=name, link_order=order,
                                    calls_per_sample=expected["calls_per_sample"]))
                print(f"{name} seed {seed} {order} matched", flush=True)
    verified = load(saved / "verification.json")
    if selected is not None:
        verified["checksums"] = {case["name"]: verified["checksums"][case["name"]] for case in cases}
    report = {"verification": {k: verified[k] for k in ("seed", "checksums")}, "worker_text": code,
              "ordinary": ordinary, "records": records, "offsets": offsets,
              "all_checksums_match": True, "translated_object_text_equal": True, "function_alignment": 128}
    out.mkdir(parents=True, exist_ok=True)
    (out / "placement.json").write_text(json.dumps(report, indent=2) + "\n")
    with (out / "comparison.tsv").open("w") as f:
        for row in table(records, offsets):
            print(*row, sep="\t", file=f)


def arguments(description):
    parser = argparse.ArgumentParser(description=description)
    for arm in ("before", "after"):
        parser.add_argument("--" + arm, type=Path, nargs=2, required=True, metavar=("TREE", "PYTHON"))
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--smoke", action="store_true", help="shorten the cohorts for a local functionality check")
    return parser.parse_args()


def instructions(out, key, arm, obj):
    args = ["otool", "-tvV"] if MAC else ["objdump", "-dr"]
    text = command([*args, obj.name], cwd=obj.parent)
    (out / f"{key}-{arm}.txt").write_text(text)


def measure(before, after, cases, out, smoke):
    from . import paired

    with TemporaryDirectory(prefix="vive-placement-") as tmp:
        work = Path(tmp)
        args = argparse.Namespace(before=before, after=after, out=work / "paired", cases=cases)
        args.blocks, args.sample_ms, args.seed = (4, 0.2, [101]) if smoke else (15, 5.0, [101, 202])
        paired.measure(args, work)
        offsets = ["natural", "0", "48"] if smoke else ["natural", *map(str, range(0, 128, 16))]
        controlled(work, args.out, out, args.seed, offsets)
        for key, product in load(work / "verification/build.json")["products"].items():
            for arm in ("before", "after"):
                instructions(out, key, arm, Path(product["arms"][arm]["object"]))


def main():
    args = arguments(__doc__)
    measure(args.before, args.after, CASES[platform.system()] + ROWS, args.out, args.smoke)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        raise SystemExit(str(exc))
