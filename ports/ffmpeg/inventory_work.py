"""Trace FFmpeg registry roles to upstream build rules and retained Vive sources."""

import argparse
import json
import re
import sys
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inventory import OUTPUT, PORT, REGISTRIES, REVISION, STATUS, shell_words, upstream_source


LIBS = ("libavcodec", "libavdevice", "libavfilter", "libavformat", "libavutil", "libswresample", "libswscale")
SOURCE_TYPES = {".c", ".m", ".mm", ".cpp", ".S", ".asm", ".metal", ".comp", ".glsl", ".hlsl", ".cl", ".cu"}
ROLE_SUFFIX = {family: family[:-1] for family in REGISTRIES}
RULE = re.compile(r"^([A-Z0-9_-]+)-\$\(CONFIG_(\w+)\)\s*\+?=\s*(.*)$", re.MULTILINE)
OBJECT = re.compile(r"(?<![\w./-])([\w./-]+)\.o\b")
FEATURE = re.compile(r"^(\w+)_(deps|deps_any|select|suggest|conflict)=\"([^\"\n]*)\"", re.MULTILINE)
EXT_SYMBOL = re.compile(r"\b(ff_\w+)\s*=\s*\{")
MACRO = re.compile(r"^#\s*define\s+(\w+)\(([^)]+)\)\s*([^\n]*)", re.MULTILINE)
PASTED = re.compile(r"\b(ff_\w*(?:\s*##\s*\w+)+)\s*=\s*\{")
C_ARGUMENT = re.compile(r'''"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|[(),]''')
PREPARED = PORT.parents[1] / "benchmarks/studies/ffmpeg"


def registry(inventory):
    roles = {}
    for row in inventory["rows"]:
        family = row["family"]
        for name in [*row["covered"], *row["unported_names"]]:
            key = name + "_" + ROLE_SUFFIX[family]
            roles[key] = (family + ":" + name, row["covered"].get(name, {}).get("status", "unported"))
    return roles


def arguments(text):
    depth = start = 0
    for match in C_ARGUMENT.finditer(text):
        token = match.group()
        if token in {",", ")"} and depth == 0:
            yield text[start:match.start()].strip()
            start = match.end()
            if token == ")":
                break
        elif token == "(":
            depth += 1
        elif token == ")":
            depth -= 1


def descriptor_symbols(text):
    yield from EXT_SYMBOL.findall(text)
    if "##" not in text:
        return
    flat = text.replace("\\\n", " ")
    # FFmpeg generates related registrations by pasting identifier arguments
    # into symbols such as ff_<codec>_mf_encoder.
    for macro, args, body in MACRO.findall(flat):
        templates = PASTED.findall(body)
        if not templates:
            continue
        parameters = [word.strip() for word in args.split(",")]
        for call in re.finditer(rf"^\s*{macro}\s*\(([^;\n]*)", flat, re.MULTILINE):
            bindings = dict(zip(parameters, arguments(call[1])))
            for template in templates:
                tokens = [token.strip() for token in template.split("##")]
                parts = [bindings.get(token, token) for token in tokens]
                if all(part.isidentifier() for part in parts):
                    yield "".join(parts)


def upstream_objects(upstream):
    """Read object membership as written, including architecture and conditional rules."""
    files = defaultdict(list)
    definitions = defaultdict(set)
    rule = defaultdict(set)
    arch = defaultdict(set)
    alternatives = defaultdict(set)
    indirect = defaultdict(set)
    config = (upstream / "configure").read_text()
    architectures = set(shell_words(config, "ARCH_LIST")) | {"neon", "wasm"}
    for lib in LIBS:
        directory = upstream / lib
        for path in directory.rglob("*"):
            if path.suffix not in SOURCE_TYPES or "tests" in path.relative_to(directory).parts:
                continue
            relative = path.relative_to(upstream).as_posix()
            stem = relative.rsplit(".", 1)[0]
            # ffbuild/common.mak embeds GPU programs as objects after compilation.
            product = {".metal": ".metallib", ".cu": ".ptx", ".glsl": ".spv"}.get(path.suffix, "")
            files[stem + product].append(relative)
            if path.suffix in {".c", ".m", ".cpp"}:
                for symbol in descriptor_symbols(path.read_text(errors="replace")):
                    definitions[symbol].add(relative)
        for path in sorted(directory.rglob("Makefile")):
            subdirs = path.parent.relative_to(directory).parts
            if "tests" in subdirs:
                continue
            body = path.read_text().replace("\\\n", " ")
            for kind, feature, words in RULE.findall(body):
                src = {f"{lib}/{s}" for s in OBJECT.findall(words.partition("#")[0])}
                name = feature.lower()
                if any(part in architectures for part in subdirs) or kind in {"X86ASM-OBJS", "MMI-OBJS", "NEON-OBJS"}:
                    arch[name].update(src)
                elif kind == "OBJS":
                    rule[name].update(src)
                    indirect[name].update(re.findall(r"\$\(([A-Z0-9_-]+-OBJS)-yes\)", words))
                elif kind.endswith("-OBJS"):
                    alternatives[kind].update((name, obj) for obj in src)
    return files, definitions, rule, arch, {key: sorted({i for group in groups for i in alternatives[group]})
                                           for key, groups in indirect.items()}


def dependencies(config):
    result = defaultdict(dict)
    for key, relation, value in FEATURE.findall(config):
        result[key][relation] = value.split()
    return result


def registration_source(family, name, definitions):
    if family == "filters":
        return {path for prefix in ("af", "vf", "avf", "vaf", "asrc", "vsrc", "asink", "vsink", "fsrc")
                for path in definitions.get(f"ff_{prefix}_{name}", ())}
    suffix = REGISTRIES[family][2]
    return definitions.get(f"ff_{name}_{suffix}", set())


def closure(root, deps):
    """Follow mandatory configure edges. Alternative and suggested features stay separate."""
    found = set()
    pending = [root]
    while pending:
        key = pending.pop()
        if key in found:
            continue
        found.add(key)
        edges = deps.get(key, {})
        pending.extend(edges.get("select", ()))
        pending.extend(edges.get("deps", ()))
    found.discard(root)
    return sorted(found)


def work_map(upstream, inventory, studies=PREPARED):
    config = (upstream / "configure").read_text()
    deps = dependencies(config)
    files, definitions, rules, machine, alternatives = upstream_objects(upstream)
    registered = registry(inventory)
    roles = {}
    external = set()
    for group in ("EXTERNAL_LIBRARY_LIST", "EXTERNAL_AUTODETECT_LIBRARY_LIST",
                  "HWACCEL_LIBRARY_LIST", "HWACCEL_AUTODETECT_LIBRARY_LIST"):
        external.update(shell_words(config, group))

    def sources(objects):
        # Keep generated objects identifiable even without a same-stem source file.
        return sorted({candidate for stem in objects for candidate in files.get(stem, [stem + ".o"])})

    for key, (role, status) in sorted(registered.items(), key=lambda entry: entry[1]):
        family, name = role.split(":")
        owner = sorted(registration_source(family, name, definitions))
        direct = sources(rules[key])
        selected = closure(key, deps)
        selected_objects = {s for dep in selected for s in rules[dep]}
        selected_names = [registered[dep][0] for dep in selected if dep in registered]
        choice = alternatives.get(key, ())
        roles[role] = {
            "status": status, "definition": owner, "direct_sources": direct,
            "requires": deps.get(key, {}), "selected_roles": selected_names,
            "selected_sources": sources(selected_objects - rules[key]),
            "platform_sources": sources(set().union(machine[key], *(machine[dep] for dep in selected))),
            "conditional_sources": {dep: sources(obj for candidate, obj in choice if candidate == dep)
                                    for dep in sorted({candidate for candidate, _ in choice})},
            "external_dependencies": sorted((set(selected) | set(deps.get(key, {}).get("deps_any", ()))) & external),
        }
    from inventory_recovery import recovery_sources
    return {"ffmpeg": REVISION, "coverage_revision": inventory["vive_coverage_revision"],
            "roles": roles, "research": recovery_sources(studies, roles, inventory["vive_coverage_revision"])}


def implementation_groups(roles):
    groups = defaultdict(lambda: defaultdict(list))
    for role, item in roles.items():
        # An exact descriptor site is the narrowest reliable owner. Symbols generated
        # by an upstream macro instead group by their identical build object set.
        if item["definition"]:
            basis, files = "definition", item["definition"]
        elif item["direct_sources"]:
            basis, files = "direct", item["direct_sources"]
        else:
            basis, files = "selected", item["selected_sources"]
        groups[tuple(files)][basis].append(role)
    united = [(("+".join(sorted(bases)), files), sorted(role for group in bases.values() for role in group))
              for files, bases in groups.items()]
    return sorted(united, key=lambda item: (-len(item[1]), item[0]))


def summary(report):
    roles, research = report["roles"], report["research"]
    groups = implementation_groups(roles)
    materials = research["materials"]
    narrow, broad = set(), set()
    for role, evidence in research["by_role"].items():
        for match, owners in evidence.items():
            if match == "shipped_sibling_candidate":
                continue
            if any(materials[owner]["kind"] in {"retained_source", "patch_on_base"} for owner in owners):
                broad.add(role)
                if match != "shared_source_candidate":
                    narrow.add(role)
    lines = [
        f"The pinned FFmpeg source maps {len(roles):,} configurable roles to {len(groups):,} distinct sets of implementation files. "
        "The first choice is the file defining the registration, followed by direct build objects or objects selected by configure. "
        "Several registrations in one file can still implement different algorithms.",
        "", "| Largest shared source groups | Roles | No production port attributed |",
        "| --- | ---: | ---: |",
    ]
    for (_, files), names in groups[:15]:
        links = ", ".join(f"[`{p}`](https://github.com/FFmpeg/FFmpeg/blob/{REVISION}/{p})" for p in files)
        lines.append(f"| {links} | {len(names)} | {sum(roles[n]['status'] == 'unported' for n in names)} |")
    counts = research["counts"]
    kinds = Counter(x["kind"] for x in materials.values())
    lines.extend([
        "", f"The FFmpeg studies contain {counts['tracked_vive']} tracked Vive files, {counts['tracked_patch']} plain patches and "
        f"{counts.get('tracked_compressed_patch', 0)} compressed patches. "
        f"The index found {kinds['retained_source']} groups with a materialized Vive implementation or a file added by a patch, "
        f"{kinds['patch_on_base']} with edits that need their base, {kinds['snapshot_reference']} with snapshot references alone, "
        f"and {kinds['adapter_or_harness']} with an adapter or harness alone.",
        "", f"Retained Vive source or a Vive delta touches an explicit descriptor or a file unique to one registration for {len(narrow)} roles. "
        f"Another {len(broad-narrow)} roles share a touched upstream file. Inspect its actual call sites before assigning a port. "
        "The recovery index counts source groups and candidate roles separately from passed production qualifications.",
    ])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    src = parser.add_mutually_exclusive_group()
    src.add_argument("--upstream", type=Path, help="clean pinned FFmpeg tree")
    src.add_argument("--archive", type=Path, help="pinned FFmpeg codeload archive")
    src.add_argument("--map", type=Path, help="query a map already produced with --out")
    output = parser.add_mutually_exclusive_group(required=True)
    output.add_argument("--out", type=Path, help="write the full source and recovery map to a scratch file")
    output.add_argument("--component", help="inspect FAMILY:NAME, including its research candidates")
    output.add_argument("--source", help="list roles which directly compile or select an upstream source path")
    output.add_argument("--study", help="inspect retained implementation files from one study directory or patch")
    output.add_argument("--groups", action="store_true", help="show all roles grouped by their narrowest known source")
    output.add_argument("--shared", action="store_true", help="list sources selected by multiple roles, with direct and transitive users")
    output.add_argument("--summary", action="store_true", help="print a compact Markdown summary")
    parser.add_argument("--status", choices=STATUS, help="restrict --groups, --shared or --source to this production status")
    args = parser.parse_args()
    if args.map:
        report = json.loads(args.map.read_text())
    else:
        inventory = json.loads(OUTPUT.read_text())
        with tempfile.TemporaryDirectory() as work:
            report = work_map(upstream_source(args, Path(work)), inventory)
    roles = report["roles"]
    research = report["research"]
    if args.status:
        if not (args.groups or args.shared or args.source):
            parser.error("--status applies to --groups, --shared or --source")
        roles = {name: item for name, item in roles.items() if item["status"] == args.status}
    if args.component:
        if args.component not in roles:
            parser.error(f"unknown role {args.component}")
        data = dict(role=args.component, **roles[args.component],
                    research=research["by_role"].get(args.component, {}))
    elif args.source:
        data = {name: role for name, item in roles.items() if (role := next((k for k in (
            "definition", "direct_sources", "selected_sources", "platform_sources") if args.source in item[k]), None))}
    elif args.study:
        data = {}
        for key, item in research["materials"].items():
            paths = [key, *item.get("study_manifests", ())]
            for field in ("integration_sites", "shipped_sibling_sites", "materialized", "added_by_patch", "requires_base_file"):
                paths.extend(value for pair in item.get(field, ()) for value in pair)
            if any(args.study in p for p in paths):
                data[key] = item
    elif args.groups:
        data = [dict(basis=basis, sources=paths, roles=members)
                for (basis, paths), members in implementation_groups(roles)]
    elif args.shared:
        users = defaultdict(lambda: defaultdict(list))
        for name, item in roles.items():
            direct = set(item["definition"] + item["direct_sources"])
            for path in sorted(direct):
                users[path]["direct"].append(name)
            for path in sorted(set(item["selected_sources"]) - direct):
                users[path]["selected"].append(name)
        data = [dict(source=path, **groups) for path, groups in sorted(
            users.items(), key=lambda row: (-sum(map(len, row[1].values())), row[0]))
            if sum(map(len, groups.values())) > 1]
    elif args.summary:
        print(summary(report))
        return
    else:
        args.out.write_text(json.dumps(report, indent=2) + "\n")
        return
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
