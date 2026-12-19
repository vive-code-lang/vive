"""Portable interfaces and opt-in checked bodies beside target-specific native objects."""
from collections import OrderedDict, defaultdict
from contextlib import contextmanager
from dataclasses import dataclass
from io import BytesIO
import json
from operator import itemgetter
from pathlib import Path
from shlex import quote
from zipfile import BadZipFile, ZipFile, ZIP_DEFLATED
import zlib

from .contracts import worker_label
from .images import declarations, shared_rows

FORMAT = "vive-core-package-10"


@dataclass(frozen=True, slots=True)
class ArchivedWorker:
    archive: Path
    target: dict
    spec: dict

    @property
    def calls(self):
        return self.spec["calls"]


@contextmanager
def open_archive(path):
    try:
        with ZipFile(path) as archive:
            yield archive
    except (BadZipFile, zlib.error, KeyError, json.JSONDecodeError, UnicodeDecodeError) as error:
        raise ValueError(
            f"Cannot read compiled package {path}. Repack it from source with "
            f"`vive package pack DIR -o NAME.vpkg` or obtain another copy.\n{error}"
        ) from error


def metadata(path):
    with open_archive(path) as archive:
        info = json.loads(archive.read("package.json"))
        if info.get("format") != FORMAT:
            raise ValueError(f"{path} uses an unsupported Core package format. "
                             "Rebuild it from source with `vive package pack DIR -o NAME.vpkg`.")
        return info


def read(path):
    with open_archive(path) as archive:
        info = json.loads(archive.read("package.json"))
        image = json.loads(archive.read("interface.json"))
        if any(None in h["declarations"] for h in image["headers"]):
            raise ValueError(f"Missing declaration in {path}. Repack the dependency from source.")
        names = set(archive.namelist())
        for i, m in enumerate(image["members"]):
            key = f"bodies/{i}.json"
            m["body"] = json.loads(archive.read(key)) if key in names else None
        return info, image


def shared_methods(rows):
    """Core adds targets in first-seen order and lists methods by last update."""
    ordered, last = OrderedDict(), {}
    for row in rows:
        name = row[0]
        key = json.dumps(row, sort_keys=True)
        if key in ordered:
            # Move the final distinct contribution, keeping target order intact.
            ordered.move_to_end(last[name])
        else:
            last[name] = key
            ordered[key] = row
    return list(ordered.values())


def share_imports(unit):
    """Compact shared declarations before assigning archive body indices."""
    for field, label in (("headers", itemgetter("file")), ("records", itemgetter("name")),
                         ("members", lambda m: m["signature"]["name"]),
                         ("slices", lambda s: s["source"]["name"]), ("residents", itemgetter(0)),
                         ("choices", lambda row: json.dumps(row[0], sort_keys=True)),
                         ("templates", itemgetter(0)), ("templateBindings", itemgetter(0))):
        if unit.get(field):
            unit[field] = list(shared_rows(unit[field], label))
    unit["methods"] = shared_methods(unit["methods"])


def assemble(project, objects, requested, *, target, sources, data, source_members):
    pkg = project.packages[-1]
    images = [project.images.header(p) for p in project.packages]
    unit = declarations(images)
    for key in ("templates", "templateBindings"):
        if rows := [row for image in images for row in image.get(key, ())]:
            unit[key] = rows
    if data.versions:
        unit["dataReads"] = {n: refs for image in images for n, refs in image.get("dataReads", {}).items()}
    logical = project.images.logical_interfaces(project.packages)
    if logical:
        unit["logical"] = logical
    if shared := {n: s for image in images for n, s in image.get("clientSignatures", {}).items()}:
        unit["clientSignatures"] = shared
    # Downstream table evaluation can call separately compiled helpers.
    index = project.call_index
    body_names = index.reachable(index.tables).union(requested)
    # A zero grant has no selectable source procedure. Carry its checked initializer.
    body_names.update(d["procedure"]["name"] for file in unit["headers"] for d in file["declarations"]
                      if d.get("emptyValue") and d["procedure"])
    missing = requested.keys() - {"*"}
    body_keys = {}
    members = (row for p in project.packages for row in project.images.members(p))
    for member, key in members:
        symbol = member["abi"]["symbol"]
        # Generic definitions and initializers can be requested at new types
        # or during compile-time execution in a downstream package.
        d = member["signature"]
        required = symbol not in objects or d["params"] or d.get("tabulate") or d.get("byteMap")
        if key and (required or "*" in body_names or d["name"] in body_names):
            body_keys[d["name"]] = key
            missing.discard(d["name"])
        unit["members"].append(member)
    if missing:
        names = ", ".join(sorted(requested[n] for n in missing))
        raise ValueError(f"No checked body for {names}. Use --body MODULE.MEMBER for a module export. "
                         "List public names with 'vive package signature ROOT'. "
                         "An archive dependency must already include the body.")
    if any(p.binary for p in project.packages):
        # Admission compared every shared interface. Keep the replacement's
        # public table data with its worker when packing this graph again.
        source = {h["file"]: h for p, image in zip(project.packages, images)
                  if not p.binary for h in image["headers"]}
        unit["headers"] = [source.get(h["file"], h) for h in unit["headers"]]
        share_imports(unit)
    info = dict(format=FORMAT, name=pkg.name, version=pkg.version, features=list(pkg.features),
                target=target, revision=sources[-1]["revision"], sources=sources, objects={})
    if source_members:
        info["sourceMembers"] = source_members
    buf = BytesIO()
    with ZipFile(buf, "w", compression=ZIP_DEFLATED) as archive:
        def put(name, item):
            archive.writestr(name, json.dumps(item, separators=(",", ":")))
        put("interface.json", unit)
        # Admission stores checked bodies as JSON. Read only the selected
        # definitions and transfer their encoding without another parse.
        for i, member in enumerate(unit["members"]):
            if key := body_keys.get(member["signature"]["name"]):
                archive.writestr(f"bodies/{i}.json", project.images.encoded_body(key))
        for i, (symbol, (payload, spec)) in enumerate(sorted(objects.items())):
            path = f"objects/{i}.o"
            record = dict(path=path, calls=spec["calls"], runtime=spec["runtime"])
            if embedded := sorted(set(spec.get("definitions", ())) - {symbol}):
                record["definitions"] = embedded
            for key in ("threadedCleanup", "controlScope", "foreignFunctions"):
                if spec.get(key):
                    record[key] = spec[key]
            info["objects"][symbol] = record
            archive.writestr(path, payload)
        if data.versions:
            info["data"] = data.declarations
            if forwarded := {n: owner for n, owner in data.origins.items() if owner != pkg.identity}:
                info["dataOrigins"] = forwarded
            for name in data.versions:
                archive.writestr("data/" + name, data.store.get("data", name))
        put("package.json", info)
    return buf.getvalue()


def payloads(path, entries):
    """Stream selected records through a single ZIP directory read."""
    if entries:
        with open_archive(path) as archive:
            for name, member in entries.items():
                yield name, archive.read(member)


def objects(linked):
    archives = defaultdict(dict)
    for name, worker in linked.items():
        archives[worker.archive][name] = worker.spec["path"]
    for path, entries in archives.items():
        yield from payloads(path, entries)


def install(installed, package, *, restored):
    """Unchanged archive admissions in the same graph have already compared shared workers."""
    target, rows = package.archive["target"], package.archive["objects"]
    if not restored and (shared := {n: installed[n] for n in rows if n in installed}):
        with open_archive(package.path) as archive:
            for name, payload in objects(shared):
                old, row = shared[name], rows[name]
                # Calls and embedded definitions are sorted by the producer.
                fields = ("definitions", "calls", "runtime", "threadedCleanup", "controlScope")
                different = [key for key in fields if old.spec.get(key) != row.get(key)]
                if dict(old.spec.get("foreignFunctions", ())) != dict(row.get("foreignFunctions", ())):
                    different.append("foreignFunctions")
                if different or old.target != target or payload != archive.read(row["path"]):
                    members = json.loads(archive.read("interface.json"))["members"]
                    label = next((f"{worker_label(m['signature'])} ({name})"
                                  for m in members if m["abi"]["symbol"] == name), name)
                    detail = f" Object metadata differs in {', '.join(different)}." if different else ""
                    raise ValueError(f"conflicting prebuilt workers for {label} in {old.archive} "
                                     f"and {package.path}.{detail} Repack both with the same sources, "
                                     "native options, target and checked bodies available to each caller.")
    installed.update((n, ArchivedWorker(package.path, target, row)) for n, row in rows.items())


def _select_issuers(project, linked, callers, bodies, active, pending):
    """Choose whole archived callers with evidence for every competing implementation."""
    archives = {p.path: p.archive for p in project.packages if p.binary}

    def options(key):
        # Installation compared every copy of the caller and its native metadata.
        paths = archives.keys()
        for n in active.intersection(linked[key].spec["definitions"]):
            paths = paths & bodies[n]
        return {path for path in paths if key in archives[path]["objects"]}

    def select(group, shared):
        eligible = set.intersection(*(choices[key] for key in group), *(bodies[n] for n in shared))
        if not eligible:
            return False
        path = min(eligible)
        archive = archives[path]
        for key in group:
            linked[key] = ArchivedWorker(path, archive["target"], archive["objects"][key])
        return True

    def groups(pending, opaque):
        while pending:
            todo, group, definitions = {pending.pop()}, set(), set()
            while todo:
                key = todo.pop()
                group.add(key)
                for n in linked[key].spec["definitions"]:
                    if n not in definitions and n in opaque:
                        todo.update(callers[n] - group)
                    definitions.add(n)
            pending.difference_update(group)
            yield group, definitions & callers.keys()

    # Prefer a common issuer for callers of an unread definition. If
    # any caller lacks a copy issued with that body, the group cannot
    # split there, even when a separate supplier offers the body.
    unread = callers.keys() - active
    for group, names in groups(pending, unread):
        choices = {key: options(key) for key in group}
        if select(group, ()) or len(group) == 1:
            continue
        opaque = set()
        remaining = names & unread
        while remaining:
            n = remaining.pop()
            allowed = set.intersection(*(choices[k] for k in callers[n]))
            if any(choices[k].isdisjoint(bodies[n]) for k in callers[n]):
                opaque.add(n)
            else:
                allowed.update(bodies[n])
            for key in callers[n]:
                if not choices[key] <= allowed:
                    choices[key].intersection_update(allowed)
                    remaining.update(unread.intersection(linked[key].spec["definitions"]))
        for peers, embedded in groups(group, opaque):
            shared = {n for n in embedded if not callers[n].issubset(peers)}
            # This split is legal only with bodies for the crossing names.
            active.update(shared)
            select(peers, shared)


def check_definitions(project, linked, plan, pack):
    """Only the embedding issuer can attest to the checked body it used."""
    callers = defaultdict(set)
    for name, worker in linked.items():
        for n in worker.spec.get("definitions", ()):
            callers[n].add(name)
    if not callers:
        return
    bodies = defaultdict(set)
    declarations = {}
    for pkg in project.packages:
        for m in project.images.header(pkg)["members"]:
            symbol = m["abi"]["symbol"]
            if symbol in callers:
                declarations[symbol] = m["signature"]
                if m["hasBody"]:
                    bodies[symbol].add(pkg.path)

    # Repacking can combine any supplied body with a prebuilt caller.
    active = set(bodies) if pack else {n for unit in plan for n in unit["definitions"] if n in bodies}

    def conflicts():
        for n in declarations:
            issuers = {linked[key].archive for key in callers[n]}
            if len(issuers) > 1 or n in active:
                if missing := issuers - bodies[n]:
                    yield n, missing

    pending = {key for n, missing in conflicts() for key in callers[n] if linked[key].archive in missing}
    # A dormant body can allow either shared custody or separate checked
    # implementations. Resolve these choices even if the last installed
    # copies happen to agree, so package ordering cannot decide admission.
    for n, paths in bodies.items():
        if paths and n not in active and len(callers[n]) > 1:
            pending.add(next(iter(callers[n])))
    if not pending:
        return
    concrete = {n: callers[n] for n in declarations}
    _select_issuers(project, linked, concrete, bodies, active, pending)
    # A caller from a different issuer can introduce a new overlap.
    for n, missing in conflicts():
        decl = declarations[n]
        names = ", ".join(str(path) for path in sorted(missing))
        raise ValueError(f"Cannot compare an embedded implementation of {worker_label(decl)} in {names}. "
                         f"Repack from source with --body {quote(decl['name'])} "
                         "and keep this body on each repack.")
