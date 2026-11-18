"""Index retained Vive implementations without crediting a benchmark as a shipped role."""

import json
import gzip
import re
import subprocess
from collections import Counter, defaultdict
from io import BytesIO
from pathlib import Path


UPSTREAM = re.compile(r"(?:lib(?:av(?:codec|format|filter|device|util)|sw(?:scale|resample))|fftools)/")
HEADER = re.compile(r"^([ +]*)\+\+\+ (?:b/)?([^\t\n ]+)")
SYMBOL = re.compile(r"\bff_\w+")
NATIVE_CALL = re.compile(r"^\s*extern\s+c\b[^\n=]*?=\s*([a-zA-Z_]\w*)", re.MULTILINE)
CONDITION = re.compile(r"^[+ ]*#\s*(if|ifdef|ifndef|else|elif|endif)\b(.*)")
NONPRODUCT = {"test", "tests", "fixtures", "controls", "diagnostics", "issuers", "experiments"}


def source_sites(repo, revision, patches):
    """Read the exact shipped patch when a retained study only edits its Vive source."""
    if not patches:
        return {}
    stream = BytesIO(subprocess.check_output(["git", "-C", repo, "cat-file", "--batch"],
                     input="".join(f"{revision}:{path}\n" for path in patches).encode()))
    sites = defaultdict(set)
    for path in patches:
        _, _, size = stream.readline().split()
        patch = stream.read(int(size)).decode(errors="replace")
        stream.readline()
        for line in patch.splitlines():
            header = HEADER.match(line)
            if header and UPSTREAM.match(header[2]) and header[2].endswith((".c", ".m", ".cpp")):
                sites[path].add(header[2])
    return sites


def recovery_sources(directory, roles, revision):
    repo = directory.parents[2]
    tracked = subprocess.check_output(
        ["git", "-C", repo, "ls-files", "-z", "--", directory.relative_to(repo)], text=True
    ).strip("\0").split("\0")
    paths = [repo / path for path in tracked]
    shipped = set(subprocess.check_output(["git", "-C", repo, "ls-tree", "--name-only", "-r", revision,
                                          "--", "ports/ffmpeg"], text=True).splitlines())
    studies = {p.parent: json.loads(p.read_text()) for p in paths if p.name == "study.json" and
               "reservation_products" in p.relative_to(directory).parts}
    units = defaultdict(lambda: defaultdict(set))
    stats = Counter()
    excluded = defaultdict(list)
    locations = defaultdict(set)
    destinations = {}

    def group(path, study):
        if "ports/ffmpeg/" in path:
            return (Path("ports/ffmpeg") / path.split("ports/ffmpeg/", 1)[1]).parent.as_posix()
        return str(study.relative_to(directory)) if study else ""

    for folder, study in studies.items():
        for spec in study["sources"].values():
            if not isinstance(spec, dict):
                continue
            if "shared" in spec:
                shared = directory / "reservation_products/sources" / (spec["shared"] + ".json")
                spec = json.loads(shared.read_text())
                base = shared.parent
            else:
                base = folder
            for source_revision, candidates in spec.get("git_files", {}).items():
                for candidate in candidates:
                    if candidate.endswith(".vive") and "ports/ffmpeg/" in candidate:
                        units[group(candidate, folder)]["pinned_inputs"].add((source_revision, candidate))
            for path in spec.get("files", ()):
                if "ports/ffmpeg/" in path:
                    owner = group(path, folder)
                    units[owner]["study_manifests"].add(str(folder.relative_to(directory) / "study.json"))
                    if path.endswith(".vive"):
                        units[owner]["snapshot_inputs"].add(path)
                        if spec.get("base"):
                            units[owner]["pinned_inputs"].add((spec["base"], path))
            for destination, source in spec.get("source_files", {}).items():
                destinations[(base / source).resolve()] = destination
            for patch in [spec.get("patch"), *spec.get("patches", ())]:
                if isinstance(patch, str):
                    locations[(base / patch).resolve()].add(folder)

    def asset(owner, path, kind, asset_path):
        if owner:
            units[owner][kind].add((path, asset_path))

    for path in paths:
        compressed = path.name.endswith(".patch.gz")
        if path.suffix not in {".patch", ".vive"} and not compressed:
            continue
        relative = path.relative_to(directory).as_posix()
        folder = next((p for p in path.parents if p in studies), None)
        owners = locations.get(path.resolve(), ())
        stats["tracked_" + ("compressed_patch" if compressed else path.suffix[1:])] += 1
        if path.suffix == ".vive":
            destination = destinations.get(path.resolve(), relative)
            if NONPRODUCT.intersection(path.relative_to(directory).parts):
                excluded["control_or_fixture"].append(relative)
                continue
            owner = group(destination, folder)
            if owner:
                asset(owner, destination, "materialized", relative)
                units[owner]["native_calls"].update(NATIVE_CALL.findall(path.read_text()))
            else:
                excluded["unattributed"].append(relative)
            continue
        # A study patch can itself add a ports/ffmpeg/.../ffmpeg.patch. Keep
        # each upstream header attached to that provider, even in a multi-port patch.
        current = ""
        physical_owner = group(destinations.get(path.resolve(), relative), folder)
        owner = physical_owner
        upstream_site = ""
        new_file = False
        guards = []
        if compressed:
            with gzip.open(path, "rt", errors="replace") as handle:
                contents = handle.read()
        else:
            contents = path.read_text(errors="replace")
        for line in contents.splitlines():
            if line.startswith("diff --git "):
                current = ""
                upstream_site = ""
                guards.clear()
                new_file = False
                continue
            if line.startswith("--- "):
                new_file = line.split(maxsplit=1)[1].startswith("/dev/null")
            found = HEADER.match(line)
            if found:
                prefix, target = found.groups()
                if not prefix:
                    current = target
                    upstream_site = ""
                    owner = group(target, folder) if "ports/ffmpeg/" in target else physical_owner
                    if owner and target.endswith(".vive") and "ports/ffmpeg/" in target:
                        kind = "added_by_patch" if new_file else "requires_base_file"
                        if NONPRODUCT.intersection(Path(target).parts):
                            kind = "test_sources"
                        asset(owner, target, kind, relative)
                    if owner and target.endswith((".c", ".h", ".m")) and "ports/ffmpeg/" in target:
                        asset(owner, target, "native_or_test_sources", relative)
                if UPSTREAM.match(target) and (not prefix or current.endswith((".patch", ".diff"))):
                    upstream_site = target
                    guards.clear()
                    if owner and target.endswith((".c", ".m", ".h", ".cpp")):
                        units[owner]["integration_sites"].add((target, relative))
                        for f in owners:
                            units[owner]["study_manifests"].add(str(f.relative_to(directory) / "study.json"))
                continue
            if owner and current.endswith(".vive") and line.startswith("+"):
                units[owner]["native_calls"].update(NATIVE_CALL.findall(line[1:]))
            if upstream_site and owner:
                if "ff_" in line and "=" in line and "{" in line:
                    units[owner]["symbols"].update(SYMBOL.findall(line))
                condition = CONDITION.match(line)
                if condition:
                    op, expression = condition.groups()
                    if op in {"if", "ifdef", "ifndef"}:
                        vive_guard = "CONFIG_LIBVIVE_" in expression
                        guards.append(vive_guard)
                        if vive_guard:
                            units[owner]["upstream_build_switches"].add(upstream_site)
                    elif guards and op == "endif":
                        guards.pop()
                    elif guards and guards[-1]:
                        units[owner]["alternative_build_branches"].add((upstream_site, relative))

    by_source = defaultdict(set)
    by_symbol = {}
    for role, item in roles.items():
        for path in [*item["definition"], *item["direct_sources"]]:
            by_source[path].add(role)
        family, name = role.split(":")
        suffix = {"indevs": "demuxer", "outdevs": "muxer"}.get(family, family[:-1])
        if family == "filters":
            for tag in ("vf", "af", "avf", "vaf", "vsrc", "asrc", "vsink", "asink", "fsrc"):
                by_symbol["ff_" + tag + "_" + name] = role
        else:
            by_symbol["ff_" + name + "_" + suffix] = role

    index = defaultdict(lambda: defaultdict(list))
    materials = {}
    # This is a second, weaker relation: an old implementation file in a
    # currently shipped provider may never have run through all of its callers.
    siblings = sorted(path for path in shipped if path.endswith(".patch") and
                      str(Path(path).parent) in units and not units[str(Path(path).parent)].get("integration_sites"))
    sibling_sites = source_sites(repo, revision, siblings)
    for path, sites in sibling_sites.items():
        unit = units[str(Path(path).parent)]
        for site in sites:
            unit["shipped_sibling_sites"].add((site, path))
    for owner, detail in sorted(units.items()):
        explicit = {by_symbol[s] for s in detail.pop("symbols", ()) if s in by_symbol}
        direct = set()
        shared = set()
        for site, _ in detail.get("integration_sites", ()):
            possible = by_source[site]
            if len(possible) == 1:
                direct.update(possible)
            else:
                shared.update(possible)
        if detail.get("materialized") or detail.get("added_by_patch"):
            kind = "retained_source"
        elif detail.get("requires_base_file"):
            kind = "patch_on_base"
        elif detail.get("snapshot_inputs"):
            kind = "snapshot_reference"
        else:
            kind = "adapter_or_harness"
        if kind == "adapter_or_harness" and not detail.get("integration_sites"):
            continue
        sibling_roles = set()
        for path, _ in detail.get("shipped_sibling_sites", ()):
            sibling_roles.update(by_source[path])
        found_roles = {"descriptor": sorted(explicit), "unique_source": sorted(direct - explicit),
                       "shared_source_candidate": sorted(shared - explicit - direct),
                       "shipped_sibling_candidate": sorted(sibling_roles - explicit - direct - shared)}
        for match, names in found_roles.items():
            for role in names:
                index[role][match].append(owner)
        current_paths = {path for path in detail.get("snapshot_inputs", ()) if path in shipped}
        for key in ("added_by_patch", "requires_base_file", "materialized"):
            for target, _ in detail.get(key, ()):
                if "ports/ffmpeg/" in target:
                    canonical = "ports/ffmpeg/" + target.split("ports/ffmpeg/", 1)[1]
                    if canonical in shipped:
                        current_paths.add(canonical)
        materials[owner] = dict(kind=kind, roles=found_roles, paths_also_in_port=sorted(current_paths),
                                **{key: sorted(value) for key, value in detail.items() if value})
    return {"counts": dict(stats), "material_kinds": dict(Counter(m["kind"] for m in materials.values())),
            "excluded_materialized_vive": {k: sorted(v) for k, v in excluded.items()},
            "materials": materials, "by_role": dict(sorted(index.items()))}
