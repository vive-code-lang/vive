"""Preserve value signatures and refusal through their physical callers."""
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path

from . import braced, imports, packets
from .providers import Review
from .values import Module, fresh, reference


def _bridge(module, decl, proc, physical, frame, *, local=None, spelling=str):
    name = local or decl["name"]["text"]
    result = module.type(reference(decl["result"]))
    labels, args, params, roles = [], [], [], []
    lines = []
    inputs = [f for f in proc["args"] if f["live"]]
    if len(inputs) != len(decl["params"]) or any(p["mode"] not in ("value", "view") for p in decl["params"]):
        raise Review(f"preserve the input slots of {name}")
    for param, slot in zip(decl["params"], inputs):
        label = param["name"]["text"]
        ty = module.type(reference(param["type"]))
        mode = "view" if param["mode"] == "view" else "val"
        params.append(f"{mode} {label}:{slot['type']}")
        roles.append({"name": label, "type": ty, "mode": "read" if mode == "view" else mode})
        labels.append(label)
        src, dest = (ty, slot["type"]) if physical else (slot["type"], ty)
        args.append(module.slot_value(label, src, dest, spelling))
    header = f"fn {frame}({', '.join(params)})"
    caller, callee = (name, frame) if physical else (frame, name)
    lines.insert(0, f"implements {caller}({', '.join(labels)})")
    call = f"{callee}({', '.join(args)})"
    slots = {f["name"]: f["type"] for f in proc["args"] if not f["live"]}
    outputs = {side: [s for s in slots if s in proc[side]] for side in ("ok", "err")}
    for side, names in outputs.items():
        if names:
            header += (" -> " if side == "ok" else " ! ") + ", ".join(f"{n}:{slots[n]}" for n in names)
    if decl["exits"]:
        if not physical or result not in module.tags:
            raise Review(f"adapt the stored alternatives of {name} to its physical callers")
        lines.append("  match try " + call)
        for edge in decl["exits"]:
            side, tag = edge["edge"]["text"], edge["tag"]["text"]
            live = [f["text"] for f in edge["live"]]
            fields = [f["text"] for f in edge["payload"]]
            if len(live) != len(outputs[side]) or any(n not in live for n in fields):
                raise Review(f"adapt the {side} slot order of {name}")
            pattern = side + (f"({', '.join(live)})" if live else "")
            types = dict(zip(live, (slots[n] for n in outputs[side])))
            parts = [module.slot_value(n, types[n], module.type(t, checked=True))
                     for n, t in zip(fields, module.tags[result][tag], strict=True)]
            lines.append(f"    {pattern} => return {result}.{tag}({', '.join(parts)})")
    else:
        if len(outputs["ok"]) != 1 or outputs["err"]:
            raise Review(f"adapt the stored result of {name} to its physical callers")
        output, = outputs["ok"]
        src, dest = (slots[output], result) if physical else (result, slots[output])
        if args == labels and src == dest:
            return None, None, roles, result
        lines.append("  return " + module.slot_value(call + "?", src, dest))
        if local:
            header = f"fn {frame}({', '.join(params)}):{dest}"
            lines.pop(0)
    return header, "\n".join(lines), roles, result


def _redirect(src, site, keyword, name, frame):
    path, _, line = site.rpartition(":")
    row = [t for t in src.tokens if t.line == int(line)]
    if path == str(src.path) and len(row) > 1 and row[0].text == keyword:
        start = row[1].start
        end = row[1].end
        for token in row[2:]:
            if token.start != end:
                break
            end = token.end
        if src.text[start:end] in (name, name.rpartition(".")[2]):
            src.replace(start, end, frame)
            return
    src.review(0, f"resolve the physical target {name} at {site}")


def bind(selection, files):
    package = selection.package
    projections = set()
    root = Path(package["directory"])
    for unit in package["logicalModules"]:
        if not unit.get("interface") or not unit.get("core"):
            continue
        api = files[root / unit["interface"]]
        if not api.braced:
            continue
        members = [files[root / n] for n in [*unit["core"], *unit.get("surface", [])]]
        report = api.request({"operation": "migration"})
        module = Module(report)
        names = {t.text for src in [api, *members] for t in src.tokens}
        procs = {p["sourceName"]: (src, p) for src in members for p in src.procedures}
        calls = defaultdict(list)
        for src, p in procs.values():
            if not src.braced:
                for op in p["body"]:
                    for target in op["targets"]:
                        calls[target].append((src, op))
        for decl in report["tree"]["declarations"]:
            if decl["kind"] != "function":
                continue
            name = decl["name"]["text"]
            key = unit["name"] + "." + name
            if key not in procs:
                continue
            src, proc = procs[key]
            uses = calls[proc["name"]]
            physical = not src.braced
            if not physical and not uses:
                continue
            frame = fresh(names, name + "_frame")
            try:
                header, body, roles, result = _bridge(module, decl, proc, physical, frame)
            except Review as err:
                api.review(api.offset(decl["name"]["line"]), str(err))
                continue
            if header and key in selection.exports:
                header = "pub " + header
                selection.frames[key] = unit["name"] + "." + frame, not physical
            if physical:
                if header:
                    _redirect(src, proc["location"], "implements", key, frame)
                projections.add(proc["name"])
            # The public roles come from the shared declaration. Implementation
            # files may rename slots and have different standalone visibility.
            src.shared_roles[name] = dict(name=name, scope="local", public=decl["public"], kind="logical",
                declaration=dict(decl["name"], file=str(api.path)), type_params=[], parameters=roles,
                success=[dict(name="", type=result)], failure=[])
            if header:
                api.replace(len(api.text), len(api.text), "\n" + header + "\n")
                src.replace(len(src.text), len(src.text), "\n" + body + "\n")
            for client, op in uses:
                _redirect(client, op["location"], op["words"][0], key, frame if header else name)

    for client in files.values():
        if projections and client.braced:
            report = client.request({"operation": "migration"})
            symbols = report["symbols"]
            report.setdefault("projections", set()).update(symbols[n] for n in projections & symbols.keys())


@dataclass
class Worker:
    """Select matching nested calls for the trapping and refusing entries."""
    name: str
    fragment: str
    callees: dict[str, tuple[str, str]]

    def render(self, header, labels, body, direct_return):
        checked = "fn " + self.name + " [checked](" + header.partition("(")[2]
        targets = {k: name for k, (_, name) in self.callees.items()}
        if len(body) == 1 and body[0].startswith("  return "):
            return f"{header} => {direct_return({})}\n{checked} => {direct_return(targets)}"

        params = ["place " + n for n in labels]
        params.extend("syntax " + n for n, _ in self.callees.values())
        fragment = f"fragment {self.fragment}({', '.join(params)})"

        def expand(calls):
            args = ", ".join([*labels, *calls]) if calls else ".."
            return f"  expand {self.fragment}({args})"

        return "\n".join([fragment, *body, header, expand(list(self.callees)),
                          checked, expand(list(targets.values()))])


def _frame_target(src, tokens, op, target, frame):
    # The draft Core row contains the resolved target. Restrict the rewrite
    # to calls in the authoring frame, even on a line with other declarations.
    path, _, line = op["location"].rpartition(":")
    parts = target.replace(".", " . ").split()
    sites = [(pos, pos + len(alias))
             for pos, (_, (alias, (name, closure))) in src.trace("worker_alias")
             if not closure and name == target and tokens[0].start <= pos < tokens[-1].end
             and src.position(pos)[0] == int(line) and src.text.startswith(alias, pos)]
    for i in range(1, len(tokens) - len(parts)):
        j = i + len(parts)
        before = tokens[i - 1].text
        if tokens[i].line == int(line) and before != "." and (tokens[j].text == "(" or before in ("call", "invoke")):
            if [t.text for t in tokens[i:j]] == parts:
                sites.append((tokens[i].start, tokens[j - 1].end))
    if path != str(src.path) or not sites:
        src.review(tokens[0].start, f"route the physical call to {target} through {frame}")
    for start, end in sites:
        src.replace(start, end, frame)


def _slot_graph(files, modules, typed):
    """Use the identity the draft selected even for qualified or linked calls."""
    def key(location, name):
        path = Path(location.rpartition(":")[0])
        return path, modules[path].lexical(name) if path in modules else name

    edges = defaultdict(set)
    uses = defaultdict(lambda: defaultdict(list))
    procs = {}
    for path, src in files.items():
        slots = {s["name"]: s["declaration"] for s in src.signatures
                 if s["scope"] == "local" and s["kind"] in ("logical", "physical")}
        if src.braced:
            # The value compiler also gives synthetic scope and span workers
            # physical signatures. Use the authored frame declarations.
            rows = src.request({"operation": "migration"})["frames"]
            headers = {(r["line"], r["column"]) for r in rows}
            slots = {n: s for n, s in slots.items() if (s["line"], s["column"]) in headers}
        targets = {n: key(*s) for n, s in src.bindings["callees"]}
        targets.update((p["name"], key(p["location"], p["sourceName"])) for p in src.procedures)
        for p in src.procedures:
            caller = targets[p["name"]]
            if caller[0] != path:
                continue
            physical = slots.get(caller[1])
            if caller in typed:
                procs[caller] = p
            elif not physical:
                continue
            for op in p["body"]:
                for name in op["targets"]:
                    target = targets.get(name)
                    if target not in typed:
                        continue
                    edges[caller].add(target)
                    if physical:
                        offset = src.offset(physical["line"], physical["column"])
                        uses[target][src].append((offset, op))

    return procs, uses, edges


def _slot_entry(src, owner, module, decl, proc, names, target):
    """Keep conversions in the caller. A checked worker stays with its body."""
    name = decl["name"]["text"]
    if not decl["result"] or any(not p["type"] for p in decl["params"]):
        raise Review(f"supply the value and slot types of {name}")
    if worker := module.workers.get(name):
        if src is not owner:
            raise Review(f"select a checked slot entry of {name} from {owner.path.name}")
        target = worker.name

    def spelling(ty):
        key = module.target(ty)
        if src is owner or key not in module.domains:
            return ty
        if key not in module.visible:
            raise Review(f"adapt the private domain {ty} in {owner.path.name}")
        alias, _, member = ty.rpartition(".")
        path = owner.path
        if alias:
            label = module.imports[alias].replace(".", "/") + ".vive"
            if label not in owner.labels:
                raise Review(f"select the defining module of {ty} for the slot call")
            path = owner.labels[label]
        return imports.qualify(src, path, member, names)

    frame = fresh(names, name + "_frame")
    header, body, _, _ = _bridge(module, decl, proc, False, frame, local=target, spelling=spelling)
    if not header:
        return target
    src.replace(len(src.text), len(src.text), "\n" + header + "\n" + body + "\n")
    return frame


def frame_entries(files, modules, manifests):
    """Keep the refusal edge of a slot caller distinct from a value fault."""
    if not modules:
        return
    typed = {(path, d["name"]["text"]): (at, d)
             for path, module in modules.items() for at, d in module.decls.items()
             if d["kind"] == "function" and d["body"]["kind"] != "signature"}
    procs, uses, edges = _slot_graph(files, modules, typed)
    external = {k for k, callers in uses.items() if any(s.path != k[0] for s in callers)}
    exported = packets.exports(files, modules, manifests, external)
    reachable = set(uses)
    pending = list(reachable)
    while pending:
        for child in edges[pending.pop()] - reachable:
            reachable.add(child)
            pending.append(child)

    # Draft scalar lowering routed failed checks to _refused. An ordinary
    # call can propagate refusal without performing a numeric check itself.
    split = {k for k in reachable if typed[k][0] in modules[k[0]].traps
             and any(not op["targets"] and "_refused" in op["words"] for op in procs[k]["body"])}
    while parents := {k for k in reachable - split if edges[k] & split}:
        split.update(parents)
    for path, name in sorted(split):
        module = modules[path]
        at, d = typed[path, name]
        if d["body"]["kind"] != "statements" or d.get("type_parameters"):
            files[path].review(at, f"preserve a checked entry of {name} for slot callers")
            continue
        module.workers[name] = Worker(fresh(module.names, name + "_checked"),
                                      fresh(module.names, name + "_body"), {})
    for path, name in sorted(split):
        module = modules[path]
        if worker := module.workers.get(name):
            for provider, child in sorted(edges[path, name] & split):
                if provider != path:
                    files[path].review(typed[path, name][0], f"select a checked entry of {child} from {provider.name}")
                elif child in module.workers:
                    worker.callees[child] = fresh(module.names, child + "_call"), module.workers[child].name

    names = {path: module.names for path, module in modules.items()}
    for k, callers in uses.items():
        path, name = k
        module = modules[path]
        at, decl = typed[k]
        owner = files[path]
        if name in module.workers:
            callers.setdefault(owner, [])
        for src, sites in callers.items():
            if src.path not in names:
                names[src.path] = {t.text for t in src.tokens}
            written = getattr(owner, "package_members", {}).get(name, name) if src is not owner else name
            alias = src.qualifiers.get(str(path))
            if alias and dict(src.bindings["origins"]).get(name) != str(path):
                written = alias + "." + name
            try:
                if k not in exported:
                    target = _slot_entry(src, owner, module, decl, procs[k], names[src.path], written)
                elif src is owner:
                    target = exported[k]
                elif src.manifest == owner.manifest:
                    target = imports.qualify(src, path, exported[k], names[src.path])
                else:
                    route = src.dependency_names[written].rpartition(".")[0]
                    target = src.qualifiers[route] + "." + exported[k]
            except Review as err:
                src.review(at if src is owner else sites[0][0], str(err))
                continue
            if target != written:
                for offset, op in sites:
                    tokens = next(ts for ts in braced.declarations(src.tokens) if ts[0].start <= offset < ts[-1].end)
                    _frame_target(src, tokens, op, written, target)
