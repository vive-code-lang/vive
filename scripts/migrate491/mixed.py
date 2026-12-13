"""Keep a mixed package's shared value roles and private physical calls."""
from collections import defaultdict
from pathlib import Path

from .providers import Review
from .values import Module, reference


def _convert(value, original, destination):
    if destination == original:
        return value
    if destination == "bool":
        return f"{value} != 0"
    return f"{destination}({value})"


def _bridge(module, decl, proc, physical, frame):
    name = decl["name"]["text"]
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
        if dest == "bool" and src != dest:
            lines.append(f"  guard {label} <= 1")
        args.append(_convert(label, src, dest))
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
            parts = [_convert(n, types[n], module.type(t, checked=True))
                     for n, t in zip(fields, module.tags[result][tag], strict=True)]
            lines.append(f"    {pattern} => return {result}.{tag}({', '.join(parts)})")
    else:
        if len(outputs["ok"]) != 1 or outputs["err"]:
            raise Review(f"adapt the stored result of {name} to its physical callers")
        output, = outputs["ok"]
        src, dest = (slots[output], result) if physical else (result, slots[output])
        if args == labels and src == dest:
            return None, None, roles, result
        lines.append("  return " + _convert(call + "?", src, dest))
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


def bind(package, files):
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
            frame = name + "_frame"
            while frame in names:
                frame += "_"
            names.add(frame)
            try:
                header, body, roles, result = _bridge(module, decl, proc, physical, frame)
            except Review as err:
                api.review(api.offset(decl["name"]["line"]), str(err))
                continue
            if header and key in package["exports"]:
                src.review(0, f"preserve the public native frame of {key}")
                continue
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
