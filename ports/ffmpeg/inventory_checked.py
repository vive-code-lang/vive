"""Reproduce available Surface workers in FFmpeg archives and linked programs."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import csv
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from definition_linkmap import member_name, relink


def command(args, **options):
    return subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE, **options)


def defined_symbols(paths, cwd):
    if not paths:
        return
    data = subprocess.check_output(["nm", "-A", "-P", "-g", *paths], cwd=cwd, text=True)
    for line in data.splitlines():
        filename, sep, tail = line.partition(":")
        words = tail.split()
        if sep and len(words) > 1 and words[1] == "T":
            symbol = words[0].removeprefix("_")
            if symbol.startswith("vive_"):
                yield filename, symbol, words[0]


def link_recipes(build, programs):
    recipe = subprocess.check_output(["make", "-sn", "V=1", "-W", "libavutil/libavutil.a", *programs],
                                     cwd=build, text=True)
    recipes = {}
    for line in recipe.splitlines():
        args = shlex.split(line)
        if "-o" not in args or (program := args[args.index("-o") + 1]) not in programs:
            continue
        recipes[program] = args
    return recipes


def consumed_archives(build, recipes):
    archives = defaultdict(set)
    for program, args in recipes.items():
        search = [(build / arg[2:]).resolve() for arg in args if arg.startswith("-L")]
        for word in args:
            if word.startswith("-lvive_"):
                path = next((p for root in search if (p := root / ("lib" + word[2:] + ".a")).is_file()), None)
            elif word.endswith(".a") and "libvive_" in word:
                path = (build / word).resolve()
            else:
                continue
            if path:
                archives[path.resolve()].add(program)
    return archives


def instructions(objdump, path, symbols):
    if not symbols:
        return {}
    data = subprocess.check_output([objdump, "--disassemble-symbols=" + ",".join(sorted(symbols)), path], text=True)
    labels = {}
    current = None
    for line in data.splitlines():
        if match := re.fullmatch(r"\s*[\da-fA-F]+ <([^>]+)>:", line):
            current = match[1]
            labels[current] = []
        elif current and (match := re.match(r"\s*[\da-fA-F]+:\s*([0-9a-fA-F ]+)\t", line)):
            labels[current].append(match[1].replace(" ", ""))
    return {name: "".join(words) for name, words in labels.items() if words}


def source_index(tree):
    result = defaultdict(list)
    pattern = re.compile(r"^(?:(?:pub|private)\s+)?fn\s+([a-zA-Z_]\w*)\b", re.M)
    for directory in ("core/std", "ports/ffmpeg"):
        for path in sorted((tree / directory).rglob("*.vive")):
            for name in set(pattern.findall(path.read_text(errors="replace"))):
                result[name].append(path)
    return result


def audit(args):
    tree, providers, build, out = (p.resolve() for p in (args.tree, args.providers, args.build, args.out))
    out.mkdir(parents=True, exist_ok=True)
    native = (args.native or tree / "core/.lake/build/bin/nativeC").resolve()
    sources = source_index(tree)
    objects = defaultdict(list)
    available = [str(p.relative_to(providers)) for p in sorted(providers.rglob("*.o")) if p.with_suffix(".c").exists()]
    for obj, symbol, raw in defined_symbols(available, providers):
        if not args.symbol or symbol in args.symbol:
            objects[symbol].append((providers / obj, raw))
    recipes = link_recipes(build, args.program)
    archives = consumed_archives(build, recipes)
    maps, replays = {}, {}
    if args.apple_link_maps:
        for program, recipe in recipes.items():
            maps[program], replays[program] = relink(build, program, recipe, out)
        (out / "link-replays.json").write_text(json.dumps(replays, indent=2) + "\n")
    members = defaultdict(list)
    for member, name, _ in defined_symbols(sorted(archives), build):
        if (pair := member_name(member)) and name in objects:
            members[name].append(pair)
    binaries = {}
    for program in args.program:
        wanted = {raw for _, name, raw in defined_symbols([program], build) if name in objects}
        binaries[program] = instructions(args.objdump, build / program, wanted)

    # A source-name match finds candidates only. Every positive requires a fresh
    # successful export and exact comparison with the retained generated code.
    groups = defaultdict(set)
    for name in objects:
        for source in sources[name.removeprefix("vive_")]:
            groups[source].add(name)
    allow_foreign = args.include_foreign
    def reproduce(item):
        src, names = item
        with tempfile.TemporaryDirectory(dir=out) as temp:
            args = [native, "export-many", src, temp]
            for name in sorted(names):
                args += [name.removeprefix("vive_"), name]
            grants = []
            proc = command(args, cwd=tree / "core")
            error = proc.stderr.decode(errors="replace").strip()
            while proc.returncode and allow_foreign:
                match = re.search(r"requires host trust for declaring module '([^']+)'", error)
                if not match:
                    break
                declaring = Path(match[1]).resolve()
                if not declaring.is_relative_to(tree) or declaring in grants:
                    break
                grants.append(declaring)
                args.extend(("--trust-foreign-module", declaring))
                proc = command(args, cwd=tree / "core")
                error = proc.stderr.decode(errors="replace").strip()
            matches = []
            if proc.returncode == 0:
                for name in names:
                    emission = (Path(temp) / (name + ".c")).read_bytes()
                    for obj, _ in objects[name]:
                        if emission == obj.with_suffix(".c").read_bytes():
                            matches.append((name, obj, src))
            return matches, (str(src.relative_to(tree)), proc.returncode, ",".join(str(g.relative_to(tree)) for g in grants), error)
    exports = defaultdict(list)
    attempts = []
    grants = {}
    with ThreadPoolExecutor() as pool:
        for found, attempt in pool.map(reproduce, sorted(groups.items())):
            attempts.append(attempt)
            grants[attempt[0]] = attempt[2]
            for name, obj, src in found:
                exports[(name, obj)].append(src)

    def check(entry):
        name, obj, raw = entry
        modules = exports.get((name, obj), ())
        status = "no automatically matched export"
        in_archive = []
        machine = []
        mapped = []
        diagnostic = ""
        forced_header = ""
        if modules:
            status = "reproduced generated C"
            with tempfile.TemporaryDirectory(dir=out) as temp:
                fresh = Path(temp) / obj.name
                cc = [args.cc, "-std=c11", "-O2", "-fPIC", "-I", tree / "core/runtime",
                      "-I", obj.parent, "-c", obj.with_suffix(".c"), "-o", fresh]
                headers = sorted(obj.parent.glob("vive_*.h"))
                for header in [None, *headers]:
                    p = command([*cc, *(["-include", header] if header else [])])
                    diagnostic = p.stderr.decode(errors="replace").strip()
                    if p.returncode == 0 and fresh.read_bytes() == obj.read_bytes():
                        forced_header = str(header.relative_to(providers)) if header else ""
                        break
                if p.returncode == 0 and fresh.read_bytes() == obj.read_bytes():
                    status = "reproduced object"
                    for archive, member in members[name]:
                        data = subprocess.check_output(["ar", "-p", archive, member])
                        if data == fresh.read_bytes():
                            in_archive.append((archive, member))
                    if in_archive:
                        status = "reproduced archive member"
                        words = instructions(args.objdump, obj, {raw}).get(raw)
                        for program, image in binaries.items():
                            if (words and image.get(raw) == words and
                                    any(program in archives[archive] for archive, _ in in_archive)):
                                machine.append(program)
                        mapped = [program for program, mapping in maps.items() if mapping.get(raw) in in_archive]
                        if machine:
                            status = "matched linked entry instructions"
                        if mapped:
                            status = "matched original program through linker map"
        return (name, str(obj.relative_to(providers)), status, ",".join(str(p.relative_to(tree)) for p in modules),
                ",".join(f"{p.name}({member})" for p, member in in_archive), ",".join(sorted(machine)), ",".join(sorted(mapped)),
                ",".join(sorted(p for p, image in binaries.items() if raw in image)),
                ",".join(sorted({g for p in modules for g in grants[str(p.relative_to(tree))].split(",") if g})),
                forced_header, diagnostic)

    rows = []
    with ThreadPoolExecutor() as pool:
        for row in pool.map(check, [(name, obj, raw) for name in sorted(objects) for obj, raw in objects[name]]):
            rows.append(row)
    for filename, fields, data in (("workers.csv", ("symbol", "retained_object", "evidence", "matched_surface_modules",
             "matched_selected_archive_members", "same_entry_in_programs", "member_mapped_in_programs", "entry_symbol_in_programs", "foreign_modules_in_replay", "forced_header", "compiler_diagnostic"), rows),
             ("exports.csv", ("source_candidate", "export_exit", "foreign_modules_in_replay", "diagnostic"), attempts)):
        with (out / filename).open("w", newline="") as dst:
            writer = csv.writer(dst)
            writer.writerow(fields)
            writer.writerows(data)
    summary = dict(named_symbols=len(objects), retained_object_entries=len(rows), source_candidates=len(groups),
                   archive_arguments=len(archives), levels=Counter(row[2] for row in rows))
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tree", required=True, type=Path, help="Vive source snapshot used by the build")
    parser.add_argument("--providers", required=True, type=Path, help="retained C/object/archive tree")
    parser.add_argument("--build", required=True, type=Path, help="configured FFmpeg product")
    parser.add_argument("--program", required=True, action="append", help="linked program target, e.g. ffmpeg_g")
    parser.add_argument("--native", type=Path, help="nativeC from the source snapshot")
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--apple-link-maps", action="store_true", help="relink Mach-O programs and compare their sections and symbol addresses")
    parser.add_argument("--include-foreign", action="store_true", help="replay declared host boundaries named by nativeC and record each grant")
    parser.add_argument("--symbol", action="append", help="restrict to a worker, repeatable")
    parser.add_argument("--out", required=True, type=Path)
    audit(parser.parse_args())
