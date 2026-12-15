"""Materialize immutable package data independently of native workers."""
import json

from .compiler import write
from .manifest import closure, encode, exported_member


class Regions:
    def __init__(self, project, session):
        self.store, self.work = session.store, session.work
        self.declarations, self.origins, self.versions = {}, {}, {}
        self.owner_tables = {}
        # Resolution orders dependencies before importers. Each producer sees
        # only its own declarations and dependencies, including method choices.
        for pkg in project.packages:
            if not pkg.data:
                continue
            origins = pkg.archive.get("dataOrigins", {}) if pkg.binary else {}
            for name, row in pkg.data.items():
                owner = origins.get(name, pkg.identity)
                prior = self.origins.setdefault(name, owner)
                if prior != owner:
                    raise ValueError(f"duplicate data symbol {name!r} from {prior} and {owner}")
                if self.declarations.setdefault(name, row) != row:
                    raise self.conflict(name, "declarations")
            if pkg.binary:
                self.archive(pkg)
            else:
                scope = [*closure(pkg), pkg]
                base = [session.identity, {p.key: project.structure[p.key] for p in scope}]
                self.generate(scope, project.images, project.body_versions, base, session.compiler, session.stats)
            for name in pkg.data:
                self.versions[name] = self.store.expected("data", name)

    def conflict(self, name, what):
        return ValueError(f"data.{name}: conflicting {what}. Use matching builds of {self.origins[name]}.")

    def publish(self, name, key, payload, declarations=None):
        size = self.declarations[name]["size"]
        if len(payload) != size:
            raise ValueError(f"data.{name}: expected {size} bytes, got {len(payload)}")
        changed = payload != self.store.get("data", name)
        if changed and name in self.versions:
            raise self.conflict(name, "bytes")
        # A matching archive leaves the checked initializer's inputs intact.
        if key is None and not changed:
            return
        inputs_changed = self.store.save_if_changed("data-inputs", name, encode(key or {}))
        if changed or (declarations and inputs_changed):
            source = definition(name, payload)
            if declarations:
                source += declarations()
            if changed or source != self.store.get("data-c", name):
                self.store.save("data", name, payload)
                self.store.save("data-c", name, source)

    def archive(self, pkg):
        from .distribution import payloads

        # An archive and its shared definitions may change independently.
        admission = self.store.expected("admission", pkg.key)
        previous, versions = self.store.json("archive-data", pkg.key, (None, {}))
        if admission != previous:
            versions = {}
        changed = {n: "data/" + n for n in pkg.data if versions.get(n) != self.store.expected("data", n)}
        for name, payload in payloads(pkg.path, changed):
            self.publish(name, None, payload)
            versions[name] = self.store.expected("data", name)
        if changed:
            self.store.save("archive-data", pkg.key, encode([admission, versions]))

    def signatures(self, name, units):
        """Publish the C prototypes and let the target compiler lay out opaque owners."""
        aliases, synonyms = {}, {}
        for info in units.values():
            for decl in info.get("type_extents", ()):
                if target := decl.get("aliasOf"):
                    public = decl["name"]
                    # A callback names the canonical struct tag. Its public
                    # spelling is a typedef, so preserve the tag in the row.
                    if target.startswith(("vv_take_", "vv_buffer_take_", "vv_slot_take_")):
                        synonyms[public] = target
                        continue
                    first = aliases.setdefault(target, public)
                    if public != first:
                        synonyms[public] = first

        def spelling(t):
            # Keep const and pointer qualifiers on the declared typedef.
            return " ".join(aliases.get(part, part) for part in t.split(" ")) if aliases else t

        entries = {symbol: (unit, args) for unit, info in units.items() for symbol, args in info["signatures"].items()}
        types, functions, owners = {}, {}, {}
        for symbol in sorted(entries):
            unit, args = entries[symbol]
            row = []
            for t in map(spelling, args):
                if t not in types:
                    types[t] = len(types)
                    carrier = t.removeprefix("const ")
                    if carrier.startswith(("vv_owned_", "vv_snapshot_")) and carrier.endswith(" *"):
                        owners[carrier[:-2]] = unit
                row.append(types[t])
            functions[symbol] = row
            for _, t in units[unit].get("results", {}).get(args[0], ()):
                if t.startswith("vv_snapshot_"):
                    owners.setdefault(spelling(t), unit)
        def member(t):
            if isinstance(t, list):
                return [types.setdefault(spelling(arg), len(types)) for arg in t]
            return spelling(t)

        document = dict(functions=functions)
        if synonyms:
            document["aliases"] = synonyms
        for kind in ("results", "objects"):
            layouts = {key: fields for info in units.values()
                       for key, fields in info.get(kind, {}).items()}
            if layouts:
                document[kind] = {spelling(key): [(field, member(t)) for field, t in fields]
                                  for key, fields in layouts.items()}
        document["types"] = list(types)
        key = {"prototypes": True}
        if owners:
            document["owners"] = list(owners)
            self.owner_tables["vv_owners_" + name] = len(owners)
            # One declaring header per owner suffices. A private layout can
            # change without changing any function's C signature.
            key["headers"] = {unit: self.store.expected("entry-header", unit)
                              for unit in dict.fromkeys(owners.values())}

        def layouts():
            lines = [self.store.get("entry-header", unit).decode() for unit in key["headers"]]
            lines.append(f"const size_t vv_owners_{name}[][3] = {{")
            for t in owners:
                field = "ready" if t.startswith("vv_snapshot_") else "drop"
                lines.append(f"  {{sizeof({t}), _Alignof({t}), offsetof({t}, {field})}},")
            return "\n".join([*lines, "};", ""])

        payload = encode(document).encode() + b"\0"
        self.declarations[name] = {"size": len(payload)}
        self.publish(name, key, payload, layouts if owners else None)
        self.versions[name] = self.store.expected("data", name)

    def generate(self, scope, images, bodies, base, compiler, stats):
        from graphlib import TopologicalSorter, CycleError
        pkg = scope[-1]
        calls = None
        jobs, graph = {}, {}

        def query(mode, name, init, needed, files=()):
            req = dict(packages=images.link_inputs(scope, needed), root=init,
                       size=pkg.data[name]["size"], byteFiles=files)
            result = self.work / "initialized"
            try:
                compiler(mode, write(self.work / "initializer", req), result)
            except ValueError as error:
                raise ValueError(f"data.{name} ({init}): {error}") from error
            return result.read_bytes()

        for name, row in pkg.data.items():
            init = exported_member(pkg, images.header(pkg), row["init"])
            source = [base, row["size"], init]
            prior = self.store.json("data-inputs", name, {})
            # An unchanged dependency closure needs no worker index or body reads.
            if prior.get("source") == source and all(bodies.get(n) == v for n, v in prior["calls"].items()):
                dependencies = prior["calls"]
                refs = prior["reads"]
            else:
                if calls is None:
                    calls = images.call_index(scope)
                    reads = {n: refs for p in scope for n, refs in images.header(p).get("dataReads", {}).items()}
                needed = calls.reachable([init])
                dependencies = {n: bodies.get(n) for n in needed}
                refs = {ref for n in needed for ref in reads.get(n, ())}
                # An unselected generic implementation can read its caller's
                # output. Only concrete selections create ordering edges.
                if refs and not needed.isdisjoint(calls.methods):
                    refs = json.loads(query("data-reads", name, init, needed))
            graph[name] = sorted(refs)
            jobs[name] = init, dependencies, source, prior

        try:
            order = tuple(TopologicalSorter(graph).static_order())
        except CycleError as error:
            raise ValueError("cyclic data initializer: " + " -> ".join(error.args[1])) from error
        for name in order:
            if name not in jobs:  # imported
                continue
            init, dependencies, source, prior = jobs[name]
            refs = graph[name]
            key = dict(source=source, calls=dependencies, reads={n: self.store.expected("data", n) for n in refs})
            if prior != key:
                self.publish(name, key, query("data", name, init, dependencies, self.files(refs)))
                stats["evaluated"].append(name)

    def files(self, names):
        result = []
        for name in names:
            path = self.work / f"data-{name}.bin"
            if not path.exists():
                path.write_bytes(self.store.get("data", name))
            result.append((name, str(path)))
        return result

    def header(self):
        if not self.versions:
            return b""
        lines = ['#include <stdint.h>', '#ifdef __cplusplus', 'extern "C" {', '#endif']
        for name, row in self.declarations.items():
            lines.append(f'extern const uint8_t {name}[{row["size"]}];')
        if self.owner_tables:
            lines.insert(0, "#include <stddef.h>")
            for name, count in self.owner_tables.items():
                lines.append(f"extern const size_t {name}[{count}][3];")
        return "\n".join([*lines, '#ifdef __cplusplus', '}', '#endif', '']).encode()

    def objects(self, tools, stats):
        for i, (name, revision) in enumerate(self.versions.items()):
            key = encode([name, tools.config])
            obj = self.work / f"data{i}.o"
            if self.store.json("data-version", key) == revision:
                obj.write_bytes(self.store.get("data-object", key))
            else:
                source = obj.with_suffix(".c")
                source.write_text(self.store.get("data-c", name))
                tools.compile(obj)
                self.store.save("data-object", key, obj.read_bytes())
                self.store.save("data-version", key, encode(revision))
                stats["objects"].append(name)
            yield obj, [key, revision]


def definition(name, payload):
    rows = (",".join(map(str, payload[i:i+32])) for i in range(0, len(payload), 32))
    return f"#include <stdint.h>\nconst uint8_t {name}[{len(payload)}] = {{\n" + ",\n".join(rows) + "\n};\n"
