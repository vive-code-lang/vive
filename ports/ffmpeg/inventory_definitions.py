"""Compare active definitions from two configured Clang builds of FFmpeg.

Each build needs the original object files, their .d files, Makefiles and sources.
See definition-audit.md for the libclang helper, output columns and limits.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import csv
from functools import cache
import gzip
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inventory_objects import dependencies
from inventory_work import LIBS, SOURCE_TYPES, upstream_objects, registry, registration_source, dependencies as configure_dependencies
from inventory import OUTPUT

MODULES = (*LIBS, "fftools")
C_SOURCE = {".c": ".i", ".m": ".mi", ".cpp": ".ii", ".mm": ".mii"}
LINE_DIRECTIVE = re.compile(rb'^[ \t]*#[ \t]*\d+[ \t]+"[^"\n]*"[^\n]*\n', re.M)
FIELDS = ("object", "unit", "file", "kind", "name", "source_status", "stock_line", "product_line",
          "stock_body_bytes", "product_body_bytes", "type", "calls", "loops", "branches", "inline_asm", "linkage",
          "object_symbol", "object_role", "other_file_same_identifier")


@cache
def original_path(build, path):
    if path.startswith("src/"):
        return path[4:]
    p = (build / path).resolve()
    src = (build / "src").resolve()
    return str(p.relative_to(src)) if p.is_relative_to(src) else None


@cache
def origin(build, path, providers):
    if name := original_path(build, path):
        return name if name.split("/", 1)[0] in MODULES else None
    actual = (build / path).resolve()
    for label, root in providers:
        if actual.is_relative_to(root):
            return f"@{label}/{actual.relative_to(root)}"
    return None


def object_inputs(build):
    units, inputs = {}, defaultdict(set)
    for module in MODULES:
        for obj in sorted((build / module).rglob("*.o")):
            target = str(obj.relative_to(build))
            if "tests" in obj.relative_to(build).parts:
                continue
            dep = obj.with_suffix(".d")
            src = [p for word in dependencies(dep) if (p := original_path(build, word))] if dep.exists() else []
            for path in src:
                inputs[path].add(target)
            unit = next((p for p in src if Path(p).suffix in SOURCE_TYPES), "")
            units[target] = unit
    return units, inputs


def recipes(build, units):
    if not units:
        return {}
    args = ["make", "-sn", "V=1"]
    for source in sorted(set(units.values())):
        args.extend(("-W", "src/" + source))
    proc = subprocess.run([*args, *units], cwd=build, stdout=subprocess.PIPE, check=True)
    jobs = {}
    for line in proc.stdout.decode().splitlines():
        if " -c " not in line or " -o " not in line:
            continue
        words = shlex.split(line) if any(c in line for c in "'\"\\") else line.split()
        target = words[words.index("-o") + 1]
        if target in units:
            jobs[target] = words
    return jobs


def symbols(build, objects):
    # POSIX nm prints an object prefix with -A on both LLVM and GNU.
    names = defaultdict(set)
    if objects:
        raw = subprocess.check_output(["nm", "-A", "-P", *objects], cwd=build, text=True)
        for line in raw.splitlines():
            obj, sep, tail = line.partition(":")
            words = tail.split()
            if sep and len(words) >= 2 and words[1].lower() != "u":
                names[obj].add(words[0])
    return names


def extract(build, command, obj, source, helper, directory, providers=(), public=False):
    temp = directory / (build.name + (".i" if public else C_SOURCE[Path(source).suffix]))
    pp = []
    skip = False
    for word in command:
        if skip:
            skip = False
        elif word in ("-MF", "-MT", "-MQ", "-o"):
            skip = True
        elif word not in ("-MMD", "-MD", "-MP", "-c"):
            pp.append(word)
    subprocess.run([*pp, "-E", "-o", temp], cwd=build, check=True, capture_output=True)
    # Preserve options affecting type parsing in the preprocessed source.
    parse = []
    for i, word in enumerate(pp):
        if word in ("-target", "--target", "-arch", "-isysroot"):
            parse.extend((word, pp[i + 1]))
        elif word.startswith(("-std=", "--target=", "-m", "-fshort-", "-fno-signed-char", "-fsigned-char",
                              "-funsigned-char", "-fblocks", "-fms-", "-fobjc-", "-fno-objc-")):
            parse.append(word)
    result = subprocess.run([helper, *(["--declarations"] if public else []), temp, *parse], cwd=build, check=True, capture_output=True)
    body = temp.read_bytes()
    definitions = {}
    for record in result.stdout.decode().splitlines():
        file, line, kind, name, typ, calls, start, end, loops, branches, asm, linkage = record.split("\t")
        file = origin(build, file, providers)
        if not file or (public and file != source):
            continue
        key = (file, kind, name)
        if key in definitions and not public:
            raise ValueError(f"{obj}: duplicate active definition {key}")
        span = body[int(start):int(end)]
        # Drop only compiler line markers. Preserve identifiers, literals, operators,
        # statement order and internal whitespace, preferring false negatives.
        span = LINE_DIRECTIVE.sub(b"\n", span)
        definitions[key] = (span, int(line), typ, ",".join(dict.fromkeys(calls.split(","))),
                            int(loops), int(branches), int(asm), linkage)
    return definitions


def compare(obj, builds, jobs, objects, syms, helper, scratch, providers):
    results, errors = [], []
    with tempfile.TemporaryDirectory(dir=scratch) as work:
        for build, commands, primary in zip(builds, jobs, objects):
            source = primary.get(obj)
            if source is None:
                results.append({})
                continue
            if obj not in commands:
                errors.append([build.name, obj, "no compile recipe"])
                results.append({})
                continue
            try:
                results.append(extract(build, commands[obj], obj, source, helper, Path(work), providers))
            except (ValueError, subprocess.CalledProcessError) as exc:
                detail = exc.stderr.decode(errors="replace") if isinstance(exc, subprocess.CalledProcessError) else str(exc)
                errors.append([build.name, obj, detail])
                results.append({})
    unit = objects[1].get(obj, objects[0].get(obj))
    rows = []
    origins = [defaultdict(set), defaultdict(set)]
    for lookup, defs in zip(origins, results):
        for file, kind, name in defs:
            lookup[(kind, name)].add(file)
    for file, kind, name in sorted(results[0].keys() | results[1].keys()):
        old, new = (r.get((file, kind, name)) for r in results)
        active = new or old
        if errors:
            state = "unverified"
        elif not old:
            state = "product only"
        elif not new:
            state = "stock only"
        elif old[0] == new[0]:
            state = "same active body" if kind == "function" else "same declaration and initializer"
        else:
            state = "different active body" if kind == "function" else "different declaration or initializer"
        symbol = "present" if new and (name in syms[obj] or "_" + name in syms[obj]) else ""
        peer = origins[0 if new else 1][(kind, name)] - {file} if not (old and new) else set()
        role = "primary" if file == unit else ("provider include" if file.startswith("@") else "include")
        rows.append((obj, unit, file, kind, name, state, old[1] if old else "", new[1] if new else "",
                     len(old[0]) if old else "", len(new[0]) if new else "", *active[2:], symbol,
                     role, ",".join(sorted(peer))))
    return rows, errors


def write_table(path, fields, rows):
    with path.open("w", newline="") as out:
        writer = csv.writer(out)
        writer.writerow(fields)
        writer.writerows(rows)


def source_queue(out, stock_tree, product_build, targets, inputs, counts):
    files, registrations, rules, arch, _ = upstream_objects(stock_tree)
    by_role = registry(json.loads(OUTPUT.read_text()))
    role_names = defaultdict(set)
    config = dict(re.findall(r"^#define CONFIG_(\w+) ([01])$", (product_build / "config_components.h").read_text(), re.M))
    concepts = configure_dependencies((stock_tree / "configure").read_text())
    flags = {}
    for name in ("config.h", "config_components.h"):
        text = (product_build / name).read_text()
        flags.update(re.findall(r"^#define ((?:CONFIG|ARCH|HAVE)_\w+) ([01])$", text, re.M))

    def observed(dependencies):
        def state(dep):
            for prefix in ("CONFIG_", "HAVE_", "ARCH_"):
                if value := flags.get(prefix + dep.upper()):
                    return f"{dep}={value}"
            return dep
        return " ".join(map(state, dependencies))

    role_rows = []
    for key, (role, _) in by_role.items():
        family, name = role.split(":")
        sources = set(registration_source(family, name, registrations))
        for stem in rules[key] | arch[key]:
            sources.update(files.get(stem, ()))
        enabled = config.get(key.upper(), "unknown")
        for path in sources:
            role_names[path].add(role)
        depends = concepts.get(key, {})
        role_rows.append((family, name, enabled, ",".join(sorted(sources)), observed(depends.get("deps", ())),
                          observed(depends.get("deps_any", ())), observed(depends.get("select", ())),
                          observed(depends.get("conflict", ()))))
    write_table(out / "config-flags.csv", ("feature", "value"), sorted(flags.items()))
    write_table(out / "registry-options.csv", ("family", "name", "product_config", "registration_or_make_sources", "requires_all", "requires_any", "selects", "conflicts"), sorted(role_rows))
    rows = []
    for module in MODULES:
        for path in sorted((stock_tree / module).rglob("*")):
            rel = str(path.relative_to(stock_tree))
            if path.suffix not in SOURCE_TYPES or "tests" in path.parts:
                continue
            users = inputs.get(rel, ())
            state = ("built as primary" if rel in targets else
                     "included by configured objects" if users else "no product dependency observed")
            ranks = counts.get(rel, Counter())
            rows.append((module, rel, state, ranks["same active body"], ranks["different active body"],
                         ranks["stock only"], ranks["product only"], ",".join(sorted(users)),
                         ",".join(sorted(role_names[rel]))))
    rows.sort(key=lambda row: (-row[3], row[1]))
    write_table(out / "source-queue.csv", ("module", "file", "product_source", "same_active_functions",
                "different_active_functions", "stock_only_functions", "product_only_functions",
                "product_objects", "registration_or_make_roles"), rows)
    return Counter(row[2] for row in rows), Counter(row[2] for row in role_rows)


def installed_headers(build):
    commands = subprocess.check_output(["make", "-sn", "V=1", "install-headers"], cwd=build, text=True)
    return {path for line in commands.splitlines() for word in shlex.split(line)
            if word.endswith(".h") and (path := original_path(build, word))}


def public_declarations(build, headers, helper, out):
    # This is how a C consumer sees each installed header, without private
    # BUILDING_*, HAVE_AV_CONFIG_H and substitution macros from FFmpeg objects.
    compiler = source_compiler(build)
    def parse(header):
        cmd = [*compiler, "-I.", "-Isrc", "-x", "c", "src/" + header]
        with tempfile.TemporaryDirectory(dir=out) as temp:
            try:
                return header, extract(build, cmd, header, header, helper, Path(temp), public=True), ""
            except subprocess.CalledProcessError as exc:
                return header, {}, exc.stderr.decode(errors="replace")
    with ThreadPoolExecutor() as pool:
        return list(pool.map(parse, sorted(headers)))


def source_compiler(build):
    config = (build / "ffbuild/config.mak").read_text()
    return shlex.split(re.search(r"^CC=(.+)$", config, re.M)[1])


def public_api(out, builds, helper):
    definitions = defaultdict(set)
    with gzip.open(out / "definitions.csv.gz", "rt", newline="") as table:
        for row in csv.DictReader(table):
            if row["product_line"] and row["linkage"] == "external":
                definitions[(row["kind"], row["name"])].add((row["file"], row["product_line"], row["source_status"]))
    catalogs = []
    errors = []
    headers = [installed_headers(build) for build in builds]
    for build, selected in zip(builds, headers):
        catalog = {}
        for header, defs, error in public_declarations(build, selected, helper, out):
            if error:
                errors.append((build.name, header, error))
            for (_, kind, name), definition in defs.items():
                catalog[header, name] = (kind, definition)
        catalogs.append(catalog)
    rows = []
    for header, name in sorted(catalogs[0].keys() | catalogs[1].keys()):
        old, new = (cat.get((header, name)) for cat in catalogs)
        kind, d = new or old
        if kind in ("function", "prototype"):
            found = definitions[("function", name)]
        else:
            found = definitions[("data", name)]
        rows.append((header, name, old[0] if old else "", new[0] if new else "", d[2], d[-1],
                     "; ".join(f"{file}:{line} [{state}]" for file, line, state in sorted(found))))
    write_table(out / "public-apis.csv", ("header", "name", "stock_declaration", "product_declaration", "type",
                                         "linkage", "product_external_definitions"), rows)
    write_table(out / "public-header-diagnostics.csv", ("build", "header", "error"), errors)
    return {"headers_stock": len(headers[0]), "headers_product": len(headers[1]),
            "header_parse_errors": len(errors), "declarations": len(rows)}


def assembly(out, builds, objects):
    rows = []
    stock, product = (b / "src" for b in builds)
    selected = {o: s for o, s in objects[1].items() if Path(s).suffix in (".asm", ".S", ".s")}
    names = symbols(builds[1], sorted(selected))
    for obj, source in sorted(selected.items()):
        unchanged = (stock / source).exists() and (stock / source).read_bytes() == (product / source).read_bytes()
        rows.append((obj, source, "same root text" if unchanged else "different or new root text", ",".join(sorted(names[obj]))))
    write_table(out / "assembly.csv", ("object", "source", "assembly_source_comparison", "object_symbols"), rows)
    return len(rows)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock-build", required=True, type=Path)
    p.add_argument("--product-build", required=True, type=Path)
    p.add_argument("--cursors", required=True, type=Path, help="built definition_cursors executable")
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--provider-root", action="append", default=[], metavar="LABEL=PATH",
                   help="identify definitions in a provider include tree (repeatable)")
    p.add_argument("--unit", action="append", help="restrict to specified FFmpeg source path (repeatable)")
    args = p.parse_args()
    builds = [p.resolve() for p in (args.stock_build, args.product_build)]
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    providers = tuple((label, Path(root).resolve()) for label, root in
                      (arg.split("=", 1) for arg in args.provider_root))
    objects, inputs = zip(*(object_inputs(b) for b in builds))
    all_objs = sorted(set(objects[0]) | set(objects[1]))
    candidates = [{o: s for o, s in units.items() if Path(s).suffix in C_SOURCE and
                   (not args.unit or s in args.unit)} for units in objects]
    selected = sorted(candidates[0].keys() | candidates[1].keys())
    with ThreadPoolExecutor() as pool:
        jobs = list(pool.map(recipes, builds, candidates))
    syms = symbols(builds[1], sorted(candidates[1]))
    write_table(out / "objects.csv", ("object", "stock_primary", "product_primary"),
                ((o, objects[0].get(o, ""), objects[1].get(o, "")) for o in all_objs))
    counts = defaultdict(Counter)
    source_counts = defaultdict(Counter)
    errors = []
    with gzip.open(out / "definitions.csv.gz", "wt", newline="") as table, ThreadPoolExecutor() as pool:
        writer = csv.writer(table)
        writer.writerow(FIELDS)
        def process(obj):
            return compare(obj, builds, jobs, candidates, syms, args.cursors.resolve(), out, providers)
        for rows, diagnostics in pool.map(process, selected):
            errors.extend(diagnostics)
            writer.writerows(rows)
            for row in rows:
                kind, status, origin = row[3], row[5], row[-2]
                counts[origin][kind + ": " + status] += 1
                if origin == "primary" and kind == "function":
                    source_counts[row[2]][status] += 1
    write_table(out / "diagnostics.csv", ("build", "object", "error"), errors)
    sources, roles = source_queue(out, (builds[0] / "src").resolve(), builds[1], set(objects[1].values()),
                                 inputs[1], source_counts)
    summary = dict(stock_build=str(builds[0]), product_build=str(builds[1]), selected_objects=len(selected),
                   selected_sources=args.unit, parse_errors=len(errors), primary=counts["primary"],
                   include_instances=counts["include"], provider_include_instances=counts["provider include"], source_files=sources, registry_config=roles)
    summary["assembly_objects"] = assembly(out, builds, objects)
    if not args.unit:
        summary["public_apis"] = public_api(out, builds, args.cursors.resolve())
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary))
    return int(bool(errors))


if __name__ == "__main__":
    raise SystemExit(main())
