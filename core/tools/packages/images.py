"""Store module interfaces, physical headers, checked frames and bodies independently."""
from operator import itemgetter
from threading import Lock

from .manifest import encode

# Compiler.Package.Unit. Module interfaces and templates travel alongside it.
UNIT_FIELDS = ("headers", "slices", "records", "members", "methods", "residents")


def supplier_order(packages):
    """A source supplier takes precedence over an archive's embedded copy."""
    return sorted(packages, key=lambda p: p.binary)


def declarations(images):
    """Collect physical declarations in package order. Select workers separately."""
    unit = {field: [] if field == "members" else [row for image in images for row in image[field]]
            for field in UNIT_FIELDS}
    if selectors := sorted({n for image in images for n in image.get("selectorTypes", ())}):
        unit["selectorTypes"] = selectors
    if choices := [row for image in images for row in image.get("choices", ())]:
        unit["choices"] = choices
    return unit


def shared_rows(rows, name):
    """Keep differing declarations for Core to compare or combine."""
    seen = {}
    for row in rows:
        key = name(row)
        if seen.get(key) != row:
            seen[key] = row
            yield row


def bounded_worker(group):
    """The empty suffix selects the worker that all slice adapters call."""
    return dict(group["entries"])[""]


def code_declarations(image):
    return (d for file in image["headers"] for d in file["declarations"]
            if d["header"]["words"][:1] == ["codes"])


def code_rows(body):
    """Yield names, ordinals and typed values from a checked codes declaration."""
    head = body[0]["words"]
    if head[0] == "columns" and any(":" in field for field in head[1:]):
        types = [field.split(":")[1] for field in head[1:]]
        for n, row in enumerate(body[1:]):
            name, *values = row["words"]
            yield name, n, zip(types, values, strict=True)
    else:
        for i, member in enumerate(name for row in body for name in row["words"]):
            name, _, ordinal = member.partition("=")
            yield name, int(ordinal) if ordinal else i, ()


def method_targets(bindings):
    for _, family in bindings["families"]:
        yield family["target"]
    for _, target in bindings["targets"]:
        yield target
    for _, target in bindings.get("receivers", ()):
        yield target


def admission_bodies(image):
    """Definitions that a downstream admission can still specialize or evaluate."""
    targets = {n for _, row in image["methods"] for n in method_targets(row)}
    for member in image["members"]:
        d = member["signature"]
        if d["name"] in targets or d["params"] or d["isMethod"] or d.get("nativeLeaf") or d.get("tabulate") or d.get("byteMap"):
            yield d["name"]


def selected_workers(edges, seeds, methods=None):
    """Visit each reachable worker once, including supplied method targets."""
    reached = set(seeds)
    pending = list(reached)
    for name in pending:
        children = edges.get(name, ())
        if methods and (targets := methods.get(name)):
            children = (*children, *targets)
        for child in children:
            if child not in reached:
                reached.add(child)
                pending.append(child)
    return reached


class CallIndex:
    def __init__(self, headers):
        self.calls, self.methods = {}, {}
        self.private, self.templates, self.tables = set(), set(), set()
        for header in headers:
            for m in header["members"]:
                decl = m["signature"]
                n = decl["name"]
                self.calls[n] = m["calls"]
                if decl["isPrivate"]:
                    self.private.add(n)
                if decl["params"]:
                    self.templates.add(n)
                if decl.get("tabulate"):
                    self.tables.add(n)
            for n, row in header["methods"]:
                self.methods.setdefault(n, []).extend(method_targets(row))
            for n, edit in header["residents"]:
                self.calls[n] = [*self.calls.get(n, []), edit["target"]]

    def reachable(self, roots):
        return selected_workers(self.calls, roots, self.methods)

    def archive_workers(self):
        # Archives can reach different roots of the same dependency. Decide
        # placement from its complete producer index before slicing the graph.
        callers = {}
        separate = {target for targets in self.methods.values() for target in targets}
        for name, callees in self.calls.items():
            for n in callees:
                if n != name and (name in self.templates or callers.setdefault(n, name) != name):
                    separate.add(n)
        return sorted(self.private & separate)


class SavedFrames:
    """Save each worker's pair of lines independently. Admission already records the worker set."""

    def __init__(self, store, package, versions):
        self.store, self.package = store, package
        self.names = versions.keys()
        self.records = store.json("memo_records", package) if self.names else None

    def key(self, name):
        return encode([self.package, name])

    def restore(self, path):
        if self.names:
            with path.open("wb") as target:
                for name in self.names:
                    target.write(self.store.get("memo_row", self.key(name)))
        return dict(previous=str(path) if self.names else None, memoRecords=self.records or [], reuseBodies=True)

    def save(self, output, members, records, cached_bodies):
        names = [m["signature"]["name"] for m in members]
        for name in self.names - names:
            self.store.save("memo_row", self.key(name), b"")
        # An omitted body retains both the input key and the frame, including locations.
        with output.with_name(output.name + ".memo").open("rb") as rows:
            for name, frame, inputs in zip(names, rows, rows, strict=True):
                if name not in cached_bodies:
                    self.store.save_if_changed("memo_row", self.key(name), frame + inputs)
        if records != self.records:
            self.store.save("memo_records", self.package, encode(records))


class Images:
    def __init__(self, store, work):
        self.store = store
        self.work = work
        self.units = {}
        self.files = set()
        self.paths = {}
        self.sequence = 0
        self.lock = Lock()

    def put(self, pkg, image, *, cached_bodies=()):
        members = []
        for m in image["members"]:
            head = dict(m)
            body = head.pop("body")
            head["hasBody"] = body is not None or m["signature"]["name"] in cached_bodies
            if body is not None:
                key = encode([pkg.key, m["signature"]["name"]])
                self.store.save_if_changed("body", key, encode(body))
            members.append(head)
        header = dict(image, members=members)
        logical = header.pop("logical", {})
        self.store.save_if_changed("header", pkg.key, encode(header))
        self.store.save_if_changed("logical", pkg.key, encode(logical))
        with self.lock:
            self.units[pkg.key] = dict(image, members=members)
            self.paths.pop(pkg.key, None)

    def header(self, pkg):
        if pkg.key not in self.units:
            header = self.store.json("header", pkg.key)
            if logical := self.store.json("logical", pkg.key):
                header["logical"] = logical
            self.units[pkg.key] = header
        return self.units[pkg.key]

    def native_catalog(self, pkg):
        """Read worker origins and public code tables without loading a warm header."""
        def collect():
            header = self.header(pkg)
            signatures = (m["signature"] for m in header["members"])
            return dict(origins=[(d["name"], d["origin"], d["sourceName"] or d["name"]) for d in signatures],
                        codes=[d for d in code_declarations(header) if len(d["header"]["words"]) == 4])

        return self.store.derive("native-catalog", pkg.key, "header", collect)

    def logical_interfaces(self, packages):
        """Read imported names without decoding every dependency's physical workers."""
        modules = {}
        for pkg in packages:
            header = self.units.get(pkg.key)
            modules.update(header.get("logical", {}) if header is not None else self.store.json("logical", pkg.key))
        return modules

    def encoded_body(self, key):
        return self.store.get("body", key)

    def members(self, pkg, names=None, required=None):
        """Yield declarations and the keys of any selected checked bodies."""
        for m in self.header(pkg)["members"]:
            name = m["signature"]["name"]
            if names is not None and name not in names:
                continue
            item = dict(m)
            keep = item.pop("hasBody") and (required is None or name in required)
            yield item, encode([pkg.key, name]) if keep else None

    def write_unit(self, path, header, rows):
        """Stream selected workers and cached bodies in their original JSON encoding to Core."""
        del header["members"]
        with path.open("w", encoding="utf-8") as out:
            out.write('{"members":[')
            for i, (member, key) in enumerate(rows):
                if i:
                    out.write(",")
                out.write('{"body":')
                out.write(self.encoded_body(key) if key else "null")
                out.write("," + encode(member)[1:])
            out.write("]," + encode(header)[1:])

    def admission_paths(self, packages, full=False):
        # Equal encodings decode identically. Supply differing copies to
        # Core even when no current entry needs their definitions.
        shared, first = set(), {}
        if not full and len(packages) > 1 and any(p.binary for p in packages):
            for p in packages:
                for member in self.header(p)["members"]:
                    d = member["signature"]
                    if member["hasBody"] and not d["params"]:
                        n = d["name"]
                        prior = first.setdefault(n, p.key)
                        if prior != p.key and n not in shared:
                            if self.encoded_body(encode([p.key, n])) != self.encoded_body(encode([prior, n])):
                                shared.add(n)
        shared = frozenset(shared)
        return [self.admission_path(p, full, shared) for p in packages]

    def admission_path(self, pkg, full=False, shared=frozenset()):
        with self.lock:
            paths = self.paths.setdefault(pkg.key, {})
            selection = full, shared
            if selection not in paths:
                path = self.work / f"dependency-{self.sequence}.json"
                self.sequence += 1
                image = self.header(pkg)
                required = None if full else shared.union(admission_bodies(image))
                self.write_unit(path, declarations([image]), self.members(pkg, required=required))
                paths[selection] = str(path)
            return paths[selection]

    def principal(self, packages, name):
        slices = (s for pkg in reversed(packages) for s in self.header(pkg)["slices"])
        return next((bounded_worker(s) for s in slices if s["source"]["name"] == name), name)

    def call_index(self, packages):
        return CallIndex(self.header(pkg) for pkg in packages)

    def review_roots(self, packages):
        """Collect local workers, registered operations and the root's public reexports."""
        root = packages[-1]
        own = self.header(root)
        roots = {m["signature"]["name"] for m in own["members"]}
        roots.update(name for name, _ in own["methods"])
        for module in own.get("logical", {}).values():
            if module["package"] == root.identity:
                roots.update(module["core"].values())
                for methods in module["inherent"].values():
                    roots.update(methods.values())

        # A slice's published symbol names the source, not the checked worker.
        principals = {}
        for pkg in packages:
            for group in self.header(pkg)["slices"]:
                if (source := group["source"]["name"]) in roots:
                    principals[source] = bounded_worker(group)
        roots.update(principals.values())
        return roots, principals

    def call_graph(self, packages, entry):
        """Report reachable declarations from admission, before worker specialization."""
        graph = self.call_index(packages)
        if entry and entry not in graph.calls:
            raise ValueError(f"unknown procedure {entry}")
        roots = [entry] if entry else [m["signature"]["name"] for m in self.header(packages[-1])["members"]]
        return dict(package=packages[-1].identity, roots=roots, nodes=self.call_nodes(packages, graph, roots))

    def call_nodes(self, packages, graph, roots):
        needed = graph.reachable(roots)
        nodes = {}
        for pkg in packages:
            for member in self.header(pkg)["members"]:
                decl = member["signature"]
                name = decl["name"]
                if name not in needed:
                    continue
                inputs = {a["name"]: a["ty"] for a in decl["args"] if a["live"]}
                aliases = {k: v for k, v in decl["sourceSlots"] if k in inputs and k != v}
                nodes[name] = dict(sourceName=decl["sourceName"], origin=decl["origin"],
                                   params=decl["params"], inputs=inputs, sourceSlots=aliases,
                                   calls=list(dict.fromkeys(graph.calls[name])),
                                   targets=list(dict.fromkeys(graph.methods.get(name, ()))))
        return nodes

    def link_inputs(self, packages, needed):
        unit = declarations([self.header(p) for p in packages])
        # Only differing copies need Core's normalized header comparison.
        files, shared = {}, set()
        for h in unit["headers"]:
            name = h.get("file") or ""
            if files.setdefault(name, h) != h:
                shared.add(name)
        unit["headers"] = [h for h in unit["headers"] if (h.get("file") or "") in shared]
        unit["records"] = list(shared_rows(unit["records"], itemgetter("name")))
        rows = (row for pkg in packages for row in self.members(pkg, names=needed))
        path = self.work / "link.json"
        self.write_unit(path, unit, rows)
        return [str(path)]

