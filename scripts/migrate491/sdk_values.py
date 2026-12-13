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


def attach(files, draft, directory, libraries):
    providers = [Path(p).resolve() for p in libraries]
    if any(not p.is_relative_to(draft / "core/std") for p in providers):
        return
    users = defaultdict(list)
    for src in files.values():
        if not src.braced or not src.value_modules:
            continue
        for imp in src.request({"operation": "migration"})["tree"]["imports"]:
            name, alias = imp["path"]["text"], imp["alias"]["text"]
            if module := src.value_modules.get(name):
                users[module].append((src, name, imports.members(src, alias)))
    occupied = {p.stem for p in directory.glob("*.vive")} if users else set()
    for module, clients in users.items():
        if all(imports.scalar_sdk(s, module, names) for s, _, names in clients):
            continue
        short = module.rpartition(".")[2]
        path = draft / "surface/std" / (short + ".vive")
        src, events = load_file(path, draft, providers)
        src.collect(events, src.files)
        select(src, set().union(*(names for _, _, names in clients)))
        # Every alias of this module must name the same nominal declarations.
        src.path = directory / (values.fresh(occupied, short + "_values") + ".vive")
        src.adapter = True
        files[src.path] = src
        for client, name, _ in clients:
            client.value_modules.pop(name, None)
            client.labels[name.replace(".", "/") + ".vive"] = str(src.path)
