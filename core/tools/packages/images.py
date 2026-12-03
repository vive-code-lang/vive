"""Query published headers independently of optional procedure bodies."""
from collections import Counter
from threading import Lock

from manifest import encode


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
        self.private, self.templates = set(), set()
        for header in headers:
            for m in header["members"]:
                decl = m["signature"]
                n = decl["name"]
                self.calls[n] = m["calls"]
                if decl["isPrivate"]:
                    self.private.add(n)
                if decl["params"]:
                    self.templates.add(n)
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


class Images:
    def __init__(self, store, work):
        self.store = store
        self.work = work
        self.units = {}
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
                value = encode(body)
                if self.store.get("body", key) != value:
                    self.store.save("body", key, value)
            members.append(head)
        header = dict(image, members=members)
        self.store.save("header", pkg.key, encode(header))
        with self.lock:
            self.units[pkg.key] = header
            self.paths.pop((pkg.key,True), None)
            self.paths.pop((pkg.key,False), None)

    def header(self, pkg):
        if pkg.key not in self.units:
            self.units[pkg.key] = self.store.json("header", pkg.key)
        return self.units[pkg.key]

    def unit(self, pkg, names=None, admission=False):
        header = self.header(pkg)
        required = set(admission_bodies(header)) if admission else None
        members = []
        for m in header["members"]:
            d = m["signature"]
            if names is not None and d["name"] not in names:
                continue
            item = {k: v for k, v in m.items() if k != "hasBody"}
            keep = m["hasBody"] and (required is None or d["name"] in required)
            item["body"] = self.store.json("body", encode([pkg.key, d["name"]])) if keep else None
            members.append(item)
        unit = dict(header, members=members)
        if admission or names is not None:
            for key in ("logical", "clientSignatures", "entryRanges"):
                unit.pop(key, None)
        return unit

    def admission_path(self, pkg, full=False):
        key = (pkg.key, full)
        with self.lock:
            if key not in self.paths:
                path = self.work / f"dependency-{self.sequence}.json"
                self.sequence += 1
                path.write_text(encode(self.unit(pkg, admission=not full)))
                self.paths[key] = str(path)
            return self.paths[key]

    def call_index(self, packages):
        return CallIndex(self.header(pkg) for pkg in packages)

    def link_inputs(self, packages, needed):
        # Name resolution is complete. Linking consults source headers only
        # to check that repeated declarations in a diamond agree.
        files = Counter(h.get("file") or "" for p in packages for h in self.header(p)["headers"])
        paths = []
        for i, pkg in enumerate(packages):
            path = self.work / f"link-{i}.json"
            unit = self.unit(pkg, names=needed)
            unit["headers"] = [h for h in unit["headers"] if files[h.get("file") or ""] > 1]
            if not any(unit.values()):
                continue
            path.write_text(encode(unit))
            paths.append(str(path))
        return paths

