"""Store module interfaces, physical headers, checked frames and bodies independently."""
from collections import Counter
from threading import Lock

from .manifest import encode

# Compiler.Package.Unit. Module interfaces and templates travel alongside it.
UNIT_FIELDS = ("headers", "slices", "records", "members", "methods", "residents")


def physical_unit(header):
    return {field: value for field, value in header.items() if field in UNIT_FIELDS}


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
        pending = list(roots)
        needed = set()
        while pending:
            name = pending.pop()
            if name not in needed:
                needed.add(name)
                pending.extend(self.calls.get(name, []))
                pending.extend(self.methods.get(name, []))
        return needed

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
    """Translate Core's ordered pairs of lines to independently replaceable rows."""

    def __init__(self, store, package, reuse):
        self.store, self.package = store, package
        self.names = store.json("memo_index", package) if reuse else None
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
        if names != self.names:
            self.store.save("memo_index", self.package, encode(names))
            for name in set(self.names or ()).difference(names):
                self.store.save("memo_row", self.key(name), b"")
        # An omitted body retains both the input key and the frame, including locations.
        with output.with_name(output.name + ".memo").open("rb") as rows:
            for name, frame, inputs in zip(names, rows, rows, strict=True):
                if name in cached_bodies:
                    continue
                key, value = self.key(name), frame + inputs
                if not self.names or self.store.get("memo_row", key) != value:
                    self.store.save("memo_row", key, value)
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
        self.store.save("header", pkg.key, encode(header))
        self.store.save("logical", pkg.key, encode(logical))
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

    def write_unit(self, path, pkg, *, names=None, required=None, shared_files=None):
        """Stream cached bodies in their original JSON encoding to Core."""
        header = physical_unit(self.header(pkg))
        rows = list(self.members(pkg, names, required))
        del header["members"]
        if shared_files is not None:
            header["headers"] = [h for h in header["headers"] if (h.get("file") or "") in shared_files]
            if not rows and not any(header.values()):
                return False
        with path.open("w", encoding="utf-8") as out:
            out.write('{"members":[')
            for i, (member, key) in enumerate(rows):
                if i:
                    out.write(",")
                out.write('{"body":')
                out.write(self.encoded_body(key) if key else "null")
                out.write("," + encode(member)[1:])
            out.write("]," + encode(header)[1:])
        return True

    def admission_path(self, pkg, full=False):
        with self.lock:
            paths = self.paths.setdefault(pkg.key, {})
            if full not in paths:
                path = self.work / f"dependency-{self.sequence}.json"
                self.sequence += 1
                required = None if full else set(admission_bodies(self.header(pkg)))
                self.write_unit(path, pkg, required=required)
                paths[full] = str(path)
            return paths[full]

    def contract_query(self, pkg, entry):
        header = self.header(pkg)
        image = physical_unit(header)
        # Source members have passed admission. Let Core decode every archive
        # member so it can diagnose missing metadata before selecting a name.
        if entry is not None and not pkg.binary:
            image["members"] = [m for m in image["members"]
                                if entry in (m["signature"]["name"], m["signature"]["sourceName"])]
        return dict(image=image, logical=header.get("logical", {}), entry=entry)

    def call_index(self, packages):
        return CallIndex(self.header(pkg) for pkg in packages)

    def call_graph(self, packages, entry):
        """Report reachable declarations from admission, before worker specialization."""
        graph = self.call_index(packages)
        if entry and entry not in graph.calls:
            raise ValueError(f"unknown procedure {entry}")
        roots = [entry] if entry else [m["signature"]["name"] for m in self.header(packages[-1])["members"]]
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
        return dict(package=packages[-1].identity, roots=roots, nodes=nodes)

    def link_inputs(self, packages, needed):
        # Name resolution is complete. Linking consults source headers only
        # to check that repeated declarations in a diamond agree.
        files = Counter(h.get("file") or "" for p in packages for h in self.header(p)["headers"])
        shared = {name for name, count in files.items() if count > 1}
        paths = []
        for i, pkg in enumerate(packages):
            path = self.work / f"link-{i}.json"
            if self.write_unit(path, pkg, names=needed, shared_files=shared):
                paths.append(str(path))
        return paths

