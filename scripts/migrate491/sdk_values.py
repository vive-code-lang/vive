"""Bring the used declarations of a bundled draft value module into the patch."""
from collections import defaultdict
from pathlib import Path

from . import braced, imports, values
from .draft import load_file


def select(src, roots):
    report = src.request({"operation": "migration"})
    tree = report["tree"]
    functions = report["checked"]["functions"]
    decls = {src.offset(*values.site(d["span"][0])): d["name"]["text"] for d in tree["declarations"]}
    groups = list(braced.declarations(src.tokens))
    rows = {decls[ts[0].start]: ts for ts in groups if ts[0].start in decls}
    # Follow type names, helpers and finalizers through the original declarations.
    live, todo = set(), list(roots)
    while todo:
        name = todo.pop()
        if name in rows and name not in live:
            live.add(name)
            refs = {t.text for t in rows[name]} & rows.keys()
            if name in functions:
                # A parameter can share an unrelated function's spelling.
                refs = refs.difference(functions).union(functions[name]["calls"])
            todo.extend(refs)
    omitted = rows.keys() - live
    kept = [ts for ts in groups if decls.get(ts[0].start) not in omitted]
    # Preserve the license header and give retained functions their own paragraphs.
    for left, right in zip(kept, kept[1:]):
        gap = "\n\n" if decls.get(right[0].start) in functions else "\n"
        src.replace(left[-1].end, right[0].start, gap)
    src.replace(kept[-1][-1].end, len(src.text), "\n")
    src.tokens = [token for ts in kept for token in ts]
    tree["declarations"] = [d for d in tree["declarations"] if d["name"]["text"] in live]
    src.provider_plans = {n: p for n, p in src.provider_plans.items() if n.rpartition(".")[2] in live}
    src.signatures = [s for s in src.signatures if s["name"] in live]
    external = {t.text for t in src.tokens} - rows.keys()
    src.bindings["used"] = [n for n in src.bindings["used"] if n in external]


def connect(client, name, alias, src, manifests):
    client.value_modules.pop(name, None)
    if not manifests:
        client.labels[name.replace(".", "/") + ".vive"] = str(src.path)
        return
    selection = manifests[client.manifest]
    selection.relocated.add(name)
    route = src.path.stem
    if client.manifest != src.manifest:
        provider = manifests[src.manifest].package
        route = provider["identity"].split("@")[0] + "." + route
        selection.use(provider, route)
    client.module_routes[name] = route
    client.dependency_names[alias + "."] = route + "."
    # The package reader checks imported signatures separately. Restore the
    # checked parent roles and terminal selections of the projected provider.
    prefix = name + "."
    report = client.request({"operation": "migration"})
    sdk = src.request({"operation": "migration"})
    report.setdefault("visible", []).extend(prefix + n for n in sdk["visible"])
    report["checked"]["functions"].update((prefix + n, fn) for n, fn in sdk["checked"]["functions"].items())
    client.provider_plans.update((prefix + n, dict(plan)) for n, plan in src.provider_plans.items())


def attach(files, draft, directory, manifests):
    users = defaultdict(list)
    for src in files.values():
        if not src.braced or not src.value_modules:
            continue
        for imp in src.request({"operation": "migration"})["tree"]["imports"]:
            name, alias = imp["path"]["text"], imp["alias"]["text"]
            if module := src.value_modules.get(name):
                key = (module, tuple(src.libraries))
                users[key].append((src, name, alias, imports.members(src, alias)))
    occupied = {}
    for (module, providers), clients in users.items():
        if all(imports.scalar_sdk(s, module, names) for s, _, _, names in clients):
            continue
        short = module.rpartition(".")[2]
        path = draft / "surface/std" / (short + ".vive")
        src, events = load_file(path, draft, providers)
        src.collect(events, src.files)
        select(src, set().union(*(names for _, _, _, names in clients)))
        # Package inputs are in dependency order. Later clients can import
        # the first client's declarations without a cycle or a second identity.
        first = clients[0][0]
        manifest = first.manifest if manifests else None
        owner = manifest.parent if manifest else directory
        if owner not in occupied:
            occupied[owner] = {p.stem for p in owner.glob("*.vive")}
            if manifest:
                units = manifests[manifest].package["logicalModules"]
                occupied[owner].update(m["name"] for m in units)
        src.path = owner / (values.fresh(occupied[owner], short + "_values") + ".vive")
        src.adapter = True
        if manifest:
            src.manifest = manifest
            src.features = first.features
            src.module_prefix = src.path.stem + "."
            src.dependency_names = {}
        files[src.path] = src
        for client, name, alias, _ in clients:
            connect(client, name, alias, src, manifests)


def workers(src):
    for key in src.qualifiers:
        file = Path(key).relative_to(src.draft / "core/std")
        yield ".".join(file.with_suffix("").parts)
