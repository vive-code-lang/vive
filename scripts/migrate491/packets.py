"""Share checked word entries between native exports and imported slot callers."""
from collections import defaultdict

from .edits import fresh
from .imports import export_worker
from .providers import Review


class Packet:
    """One scalar, concatenated product, or tag and padded alternative."""
    def __init__(self, module, ty):
        self.module = module
        self.ty = module.type(ty, checked=True)
        self.fields = [(n, Packet(module, t)) for n, t in module.products.get(self.ty, ())]
        self.arms = {tag: [Packet(module, t) for t in ts] for tag, ts in module.alternatives(ty).items()}
        if self.arms:
            self.size = 1 + max(sum(p.size for p in ps) for ps in self.arms.values())
        elif self.fields:
            self.size = sum(p.size for _, p in self.fields)
        else:
            self.size = 1

    def changed(self, argument=False):
        return bool(self.arms or self.fields or self.module.signed(self.ty) or self.ty in ("u8", "u16", "u32")
                    or argument and self.ty == "bool")

    def read(self, words, helpers):
        """Only the selected fields have their declared domains. Spare words must be zero."""
        if self.fields:
            values = [p.read(words, helpers) for _, p in self.fields]
            return f"{self.ty}({', '.join(values)})"
        if not self.arms:
            return self.module.slot_value(next(words), "word", self.ty)
        key = ("read", self.ty)
        if key not in helpers:
            name = fresh(self.module.names, "read_packet")
            locals_ = self.module.names.copy()
            args = [fresh(locals_, f"x{i}") for i in range(self.size)]
            lines = [f"fn {name} [checked]({' '.join(args)}:word):{self.ty}",
                     f"  guard {args[0]} < {len(self.arms)}"]
            for i, (tag, parts) in enumerate(self.arms.items()):
                indent = "  "
                if i + 1 < len(self.arms):
                    lines.append(f"  if {args[0]} == {i}")
                    indent += "  "
                payload = iter(args[1:])
                values = [p.read(payload, helpers) for p in parts]
                if unused := " && ".join(w + " == 0" for w in payload):
                    lines.append(indent + "guard " + unused)
                ty, _, params = self.ty.partition("<")
                constructor = ty + "." + tag + ("<" + params if params else "")
                lines.append(f"{indent}return {constructor}({', '.join(values)})")
            helpers[key] = name, lines
        args = [next(words) for _ in range(self.size)]
        return f"{helpers[key][0]}({', '.join(args)})?"

    def write(self, value, helpers):
        if not self.fields and not self.arms:
            return self.module.slot_value(value, self.ty, "word")
        key = ("write", self.ty)
        if key not in helpers:
            name = fresh(self.module.names, "write_packet")
            outputs = " ".join(f"x{i}" for i in range(self.size))
            lines = [f"fn {name}(val packet:{self.ty}) -> {outputs}:word"]
            if self.fields:
                fields = [("packet." + n, p) for n, p in self.fields]
                lines.extend("  " + s for s in self.outputs(fields, [], helpers))
            else:
                lines.append("  match packet")
                for i, (tag, parts) in enumerate(self.arms.items()):
                    names = [f"v{j}" for j in range(len(parts))]
                    pattern = tag + ("(" + ", ".join(names) + ")" if names else "")
                    body = self.outputs(zip(names, parts), [str(i)], helpers)
                    if len(body) == 1:
                        lines.append(f"    {pattern} => {body[0]}")
                    else:
                        lines.append(f"    {pattern} =>")
                        lines.extend("      " + s for s in body)
            helpers[key] = name, lines
        return f"{helpers[key][0]}({value})?"

    def outputs(self, fields, words, helpers):
        lines = []
        for place, field in fields:
            expr = field.write(place, helpers)
            if field.size == 1:
                words.append(expr)
            else:
                lanes = [f"w{len(words) + i}" for i in range(field.size)]
                lines.append(f"{', '.join(lanes)} := {expr}")
                words.extend(lanes)
        words.extend(["0"] * (self.size - len(words)))
        return [*lines, "return " + ", ".join(words)]


def _mapped(result, exits, call, outputs, helpers):
    """The C caller sees result words only when the mapped edge succeeds."""
    lines = ["  match " + call]
    for edge in exits:
        tag, side = edge["tag"]["text"], edge["edge"]["text"]
        parts = result.arms[tag]
        names = [fresh(result.module.names, "part") if side == "ok" else "_" for _ in parts]
        pattern = tag + ("(" + ", ".join(names) + ")" if names else "")
        action = "fail"
        if side == "ok":
            live = [s["text"] for s in edge["live"]]
            values = {s["text"]: p.write(n, helpers) for s, p, n in zip(edge["payload"], parts, names, strict=True)}
            if set(live) != values.keys() or len(live) != len(outputs) or any(p.size != 1 for p in parts):
                raise Review(f"preserve the native result slots for {tag}")
            action = ("return " + ", ".join(values[n] for n in live)).rstrip()
        lines.append(f"    {pattern} => {action}")
    return "\n".join(lines)


def _frame(module, fn, proc, name, exits, helpers, exported, external):
    params = [(n, Packet(module, ty)) for n, ty in fn["parameters"]]
    result = Packet(module, fn["result"])
    inputs = [s for s in proc["args"] if s["live"]]
    outputs = [s for s in proc["args"] if not s["live"]]
    # Domain values can share the C word ABI while a slot caller still
    # needs a conversion in the package that owns the nominal type.
    changed = external and ([p.ty for _, p in params] != [s["type"] for s in inputs]
                            or [result.ty] != [s["type"] for s in outputs])
    if not changed and not result.changed() and not any(p.changed(argument=True) for _, p in params):
        return
    if (sum(p.size for _, p in params) != len(inputs) or (not exits and result.size != len(outputs))
            or any(s["type"] != "word" for s in outputs)):
        raise Review(f"preserve the native result slots of {name}")
    frame = fresh(module.names, exported + "_words")
    args, slots, labels = [], [], []
    offset = 0
    for n, p in params:
        actual = inputs[offset:offset + p.size]
        offset += p.size
        mode = fn["access"].get(n)
        if mode in ("view", "edit") and p.size == 1:
            slots.append(f"{mode} {n}:{actual[0]['type']}")
            args.append(("edit " if mode == "edit" else "") + n)
            labels.append(n)
        elif all(s["type"] == "word" for s in actual):
            names = [s["name"] for s in actual]
            slots.append(f"val {' '.join(names)}:word")
            labels.extend(names)
            args.append(p.read(iter(names), helpers))
        else:
            raise Review(f"preserve the native argument {n} of {name}")
    header = f"pub fn {frame} [checked]({', '.join(slots)})"
    if outputs:
        header += " -> " + " ".join(s["name"] for s in outputs) + ":word"
    if "spawn" in fn.get("effects", ()):
        header += " !{spawn}"
    call = f"{name}({', '.join(args)})?"
    body = _mapped(result, exits, call, outputs, helpers) if exits else "  return " + result.write(call, helpers)
    return frame, labels, header, body


def exports(files, modules, manifests, external):
    if not manifests:
        return {}

    exported = {}
    names, linked = set(), defaultdict(list)
    for src in files.values():
        names.update(src.local_exports, getattr(src, "package_members", {}).values())
    for client in manifests.values():
        names.update(client.native)
        for key in client.exports:
            if provider := client.native.get(key):
                linked[provider, key].append(client)
    sources = [files[path] for path in modules if not files[path].adapter]
    definitions = {(s.manifest, p["name"] if hasattr(s, "package_members") else p["sourceName"]): (s, p)
                   for s in sources for p in s.procedures if not p["private"]}
    codecs, entries = defaultdict(dict), defaultdict(list)
    for api in sources:
        module, selection = modules[api.path], manifests[api.manifest]
        for at, decl in module.decls.items():
            name = decl["name"]["text"]
            public = getattr(api, "package_members", {}).get(name)
            key = public or api.module_prefix + name
            if decl["kind"] != "function" or key in selection.frames:
                continue
            if (api.manifest, key) not in definitions:
                continue
            src, proc = definitions[api.manifest, key]
            requested = (src.path, name) in external
            path = str(src.path)
            clients = linked.get((path, key), ())
            if not (requested or clients or key in selection.exports):
                continue
            owner = modules[src.path]
            owner.names.update(module.names, names)
            try:
                entry = _frame(owner, module.functions[name], proc, name, decl["exits"], codecs[src], public or name, requested)
            except Review as exc:
                api.review(at, str(exc))
                continue
            if not entry:
                continue
            frame, labels, header, body = entry
            names.add(frame)
            label = export_worker(api, frame)
            for client in clients:
                if client is not selection:
                    client.routes[frame][path] = client.routes[key][path]
                    client.native[frame] = path
                    client.frames[key] = frame, True
            exported[src.path, name] = frame
            if key in selection.exports:
                selection.frames[key] = label, True
            module.names.add(frame)
            module.value_bodies.add(name)
            if api is not src:
                api.replace(len(api.text), len(api.text), "\n" + header + "\n")
                header = f"implements {frame}({', '.join(labels)})"
            entries[src].extend([header, body])
    for src, frames in entries.items():
        helpers = [line for _, helper in codecs[src].values() for line in helper]
        src.replace(len(src.text), len(src.text), "\n" + "\n".join(helpers + frames) + "\n")
    return exported
