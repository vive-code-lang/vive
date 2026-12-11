"""Portable interfaces and opt-in checked bodies beside target-specific native objects."""
from collections import defaultdict
from io import BytesIO
import json
from zipfile import ZipFile, ZIP_DEFLATED


def metadata(path):
    with ZipFile(path) as archive:
        info = json.loads(archive.read("package.json"))
        if info.get("format") != "vive-core-package-1":
            raise ValueError(f"{path} uses an unsupported Core package format")
        return info


def read(path):
    with ZipFile(path) as archive:
        info = json.loads(archive.read("package.json"))
        image = json.loads(archive.read("interface.json"))
        names = set(archive.namelist())
        summaries = json.loads(archive.read("optimization.json")) if "optimization.json" in names else {}
        for i, m in enumerate(image["members"]):
            key = f"bodies/{i}.json"
            m["body"] = json.loads(archive.read(key)) if key in names else None
            m["effects"] = summaries.get(m["abi"]["symbol"])
        return info, image


def assemble(pkg, images, objects, body_names, summaries, target, sources, data, source_members, cleanup):
    unit = {field: [] for field in ("headers", "slices", "records", "members", "methods", "residents")}
    for image in images:
        for field in unit:
            unit[field].extend(image[field])
    if templates := [t for image in images for t in (image.get("templates") or ())]:
        unit["templates"] = templates
    if data.versions:
        unit["dataReads"] = {n: refs for image in images for n, refs in image.get("dataReads", {}).items()}
    logical = {n:api for image in images for n,api in image.get("logical",{}).items()}
    if logical:
        unit["logical"] = logical
        unit["clientSignatures"] = {n:s for image in images for n,s in image.get("clientSignatures",{}).items()}
        unit["entryRanges"] = {n:r for image in images for n,r in image.get("entryRanges",{}).items()}
    parts, effects, body_files = [], {}, {}
    for i, member in enumerate(unit["members"]):
        item = dict(member)
        body = item.pop("body")
        effect = item.pop("effects")
        symbol = item["abi"]["symbol"]
        if effect is not None:
            effects[symbol] = effect
        # Generic definitions and initializers can be requested at new types
        # or during compile-time execution in a downstream package.
        d = item["signature"]
        required = symbol not in objects or d["params"] or d.get("tabulate") or d.get("byteMap")
        if body is not None and (required or "*" in body_names or d["name"] in body_names):
            body_files[f"bodies/{i}.json"] = body
        parts.append(item)
    unit["members"] = parts
    info = dict(format="vive-core-package-1",name=pkg.name, version=pkg.version, features=list(pkg.features), target=target, revision=sources[-1]["revision"],
                sources=sources, objects={})
    if source_members:
        info["sourceMembers"] = source_members
    buf = BytesIO()
    with ZipFile(buf, "w", compression=ZIP_DEFLATED) as archive:
        def put(name, item):
            archive.writestr(name, json.dumps(item, separators=(",", ":")))
        put("interface.json", unit)
        if summaries:
            put("optimization.json", effects)
        for path, body in body_files.items():
            put(path, body)
        for i, (symbol, (payload, deps, runtime)) in enumerate(sorted(objects.items())):
            path = f"objects/{i}.o"
            info["objects"][symbol] = dict(path=path, calls=deps, runtime=runtime)
            for key in ("threadedCleanup", "controlScope"):
                if cleanup[symbol].get(key):
                    info["objects"][symbol][key] = True
            archive.writestr(path, payload)
        if data.versions:
            info["data"] = data.declarations
            for name in data.versions:
                archive.writestr("data/" + name, data.store.get("data", name))
        put("package.json", info)
    return buf.getvalue()


def payloads(path, entries):
    """Stream selected records through a single ZIP directory read."""
    if entries:
        with ZipFile(path) as archive:
            for name, member in entries.items():
                yield name, archive.read(member)


def objects(linked):
    archives = defaultdict(dict)
    for name, (path, _, record) in linked.items():
        archives[path][name] = record["path"]
    for path, entries in archives.items():
        yield from payloads(path, entries)


def install(installed, package):
    """Accept one copy of a shared worker only when both providers agree."""
    target, rows = package.archive["target"], package.archive["objects"]
    shared = {n: installed[n] for n in rows if n in installed}
    if shared:
        with ZipFile(package.path) as archive:
            for name, payload in objects(shared):
                if shared[name][1] != target or payload != archive.read(rows[name]["path"]):
                    raise ValueError(f"conflicting prebuilt workers for {name}")
    installed.update((n, (package.path, target, row)) for n, row in rows.items())
