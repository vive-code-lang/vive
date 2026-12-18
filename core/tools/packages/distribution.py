"""Portable interfaces and opt-in checked bodies beside target-specific native objects."""
from collections import OrderedDict, defaultdict
from contextlib import contextmanager
from dataclasses import dataclass
from io import BytesIO
import json
from operator import itemgetter
from pathlib import Path
from zipfile import BadZipFile, ZipFile, ZIP_DEFLATED
import zlib

from .contracts import worker_label
from .images import declarations, shared_rows

FORMAT = "vive-core-package-4"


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
        summaries = json.loads(archive.read("optimization.json")) if "optimization.json" in names else {}
        for i, m in enumerate(image["members"]):
            key = f"bodies/{i}.json"
            m["body"] = json.loads(archive.read(key)) if key in names else None
            m["effects"] = summaries.get(m["abi"]["symbol"])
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


def share_imports(unit, body_keys, encoded_body):
    """Compact shared declarations and remap the ZIP body indices."""
    for field, label in (("headers", itemgetter("file")), ("records", itemgetter("name")),
                         ("slices", lambda s: s["source"]["name"]), ("residents", itemgetter(0)),
                         ("choices", lambda row: json.dumps(row[0], sort_keys=True)),
                         ("routes", itemgetter(0)), ("templates", itemgetter(0)), ("templateBindings", itemgetter(0))):
        if unit.get(field):
            unit[field] = list(shared_rows(unit[field], label))
    unit["methods"] = shared_methods(unit["methods"])

    positions, bodies = {}, {}
    members = []
    for i, member in enumerate(unit["members"]):
        name = member["signature"]["name"]
        j = positions.get(name)
        key, old = body_keys.get(i), bodies.get(j)
        # Either path can supply the checked body for a shared worker.
        if (j is None or members[j] != member or
                (key and old and key != old and encoded_body(key) != encoded_body(old))):
            j = positions[name] = len(members)
            members.append(member)
        if key:
            bodies[j] = key
    unit["members"] = members
    return bodies


def assemble(project, objects, requested, *, summaries, target, sources, data, source_members):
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
    effects, body_keys = {}, {}
    members = (row for p in project.packages for row in project.images.members(p))
    for i, (member, key) in enumerate(members):
        effect = member.pop("effects")
        symbol = member["abi"]["symbol"]
        if summaries and effect is not None:
            effects[symbol] = effect
        # Generic definitions and initializers can be requested at new types
        # or during compile-time execution in a downstream package.
        d = member["signature"]
        required = symbol not in objects or d["params"] or d.get("tabulate") or d.get("byteMap")
        if key and (required or "*" in body_names or d["name"] in body_names):
            body_keys[i] = key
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
        body_keys = share_imports(unit, body_keys, project.images.encoded_body)
    info = dict(format=FORMAT, name=pkg.name, version=pkg.version, features=list(pkg.features),
                target=target, revision=sources[-1]["revision"], sources=sources, objects={})
    if source_members:
        info["sourceMembers"] = source_members
    buf = BytesIO()
    with ZipFile(buf, "w", compression=ZIP_DEFLATED) as archive:
        def put(name, item):
            archive.writestr(name, json.dumps(item, separators=(",", ":")))
        put("interface.json", unit)
        if summaries:
            put("optimization.json", effects)
        # Admission stores checked bodies as JSON. Read only the selected
        # definitions and transfer their encoding without another parse.
        for i, key in body_keys.items():
            archive.writestr(f"bodies/{i}.json", project.images.encoded_body(key))
        for i, (symbol, (payload, spec)) in enumerate(sorted(objects.items())):
            path = f"objects/{i}.o"
            record = dict(path=path, calls=spec["calls"], runtime=spec["runtime"])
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
                if shared[name].target != target or payload != archive.read(rows[name]["path"]):
                    members = json.loads(archive.read("interface.json"))["members"]
                    label = next((f"{worker_label(m['signature'])} ({name})"
                                  for m in members if m["abi"]["symbol"] == name), name)
                    raise ValueError(f"conflicting prebuilt workers for {label} in {shared[name].archive} "
                                     f"and {package.path}. Repack both archives for the same target and sources.")
    installed.update((n, ArchivedWorker(package.path, target, row)) for n, row in rows.items())
