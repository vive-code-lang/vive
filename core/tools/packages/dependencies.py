"""Index shared declarations, project scoped imports and record semantic reads."""
from collections import defaultdict

from .images import admission_bodies, method_targets
from .manifest import encode


class Scope:
    """A postorder interval plus the earlier dependencies shared with other branches."""

    def __init__(self, ordinal, parents):
        self.ordinal = self.start = ordinal
        for p in sorted(parents, key=lambda p: p.ordinal, reverse=True):
            if p.ordinal + 1 >= self.start:
                self.start = min(self.start, p.start)
        self.first = min((p.first for p in parents), default=ordinal)
        self.earlier = tuple(p for p in parents if p.first < self.start)
        if len(self.earlier) == 1 and self.earlier[0].start >= self.start:
            self.earlier = self.earlier[0].earlier

    def contains(self, n):
        if self.start <= n < self.ordinal:
            return True
        if not self.first <= n < self.start:
            return False
        pending = list(self.earlier)
        seen = set()
        while pending:
            p = pending.pop()
            if p.start <= n <= p.ordinal:
                return True
            if p.first <= n < p.start and p.ordinal not in seen:
                seen.add(p.ordinal)
                pending.extend(p.earlier)
        return False


def import_edges(product):
    """An opaque call ends at its frame. Open definitions keep their callees."""
    image = product["image"]
    edges = {"type/" + n for n in product["interfaceTypes"]}
    # A reexport may be the only reference to its defining package.
    own = {m["signature"]["name"] for m in image["members"]}
    for module in product["logical"].values():
        edges.update("proc/" + n for n in module["core"].values() if n not in own)
        edges.update("type/" + n for n in module.get("nominals", {}).values())
        edges.update("template/" + n for n in module.get("templates", {}).values())
    for name, row in image["methods"]:
        edges.add("proc/" + name)
        edges.update("proc/" + n for n in method_targets(row))
    for _, edit in image["residents"]:
        edges.add("proc/" + edit["target"])
    opened = set(admission_bodies(image))
    for name, reads in product["dependencies"]:
        if name in opened:
            edges.update("proc/" + n for n in reads["calls"])
            edges.update("type/" + n for n in reads["records"])
    for m in image["members"]:
        if m["signature"]["name"] in opened:
            edges.update("proc/" + n for n in m["calls"])
    return sorted(edges)


class Visibility:
    """Index each declaration once. An import query sees only its own ancestors."""

    def __init__(self, packages):
        self.packages = packages
        self.scopes = {}
        self.owners = defaultdict(dict)
        self.edges = {}
        self.revisions = {}
        for i, p in enumerate(packages):
            self.scopes[p.key] = Scope(i, [self.scopes[d.key] for d in p.dependencies])

    def publish(self, i, state):
        pkg = self.packages[i]
        self.revisions[i] = [pkg.key, state["revision"]]
        if pkg.binary:
            native = state["native"]
            versions = dict.fromkeys(native, state["revision"])
        else:
            native = {n: s[:2] for n, s in state["summaries"].items()}
            versions = state["versions"]
        scope = self.scopes[pkg.key]
        self.edges[i] = state.get("edges", ())
        if version := state.get("static_version", state["revision"]):
            self.owners["static/" + pkg.identity][i] = [pkg.key, version]
        for key, value in state["index"].items():
            if key == "bindings":
                for name, row in value:
                    proc = "proc/" + name
                    declaration = state["index"].get(proc) or self.lookup(scope, proc)
                    member = declaration[0]["interfaceMember"] if declaration else None
                    if row["hasDefault"]:
                        self.owners["default/" + name][i] = True
                    for kind in ("targets", "receivers", "families"):
                        for arg, target in row.get(kind, ()):
                            if member:
                                receiver = arg[0] if kind == "targets" else arg
                                observed = member_key(receiver, member["name"])
                                self.owners[observed].setdefault(i, set()).add(name)
                            selector = kind + "/" + encode([name, arg])
                            self.owners[selector][i] = target
                    for types, _ in row["targets"]:
                        receiver = None if row["hasDefault"] else types[0]
                        overrides = "overrides/" + encode([name, receiver])
                        self.owners[overrides].setdefault(i, []).append(encode(types))
                continue
            if key == "vocabulary" or key.startswith("provider/"):
                if not value:
                    continue
            else:
                # Every package belongs to the root's closure. Even an unused
                # declaration must agree where two dependency branches meet.
                for j, prior in self.owners.get(key, {}).items():
                    if scope.contains(j):
                        raise ValueError(f"{pkg.identity} redeclares imported {key}")
                    if value != prior:
                        consumer = next(p for p in self.packages if self.scopes[p.key].contains(i)
                                        and self.scopes[p.key].contains(j))
                        raise ValueError(f"duplicate visible declaration {key} in dependencies of {consumer.identity}")
                    # Let the linker compare repeated headers, available
                    # bodies and summaries whenever either image changes.
                    self.owners["overlap"][i] = self.revisions[i]
                    self.owners["overlap"][j] = self.revisions[j]
            self.owners[key][i] = value
        for n, value in native.items():
            self.owners["native/" + n][i] = value
        for kind, revisions in (("body", state["opened"]), ("full", versions)):
            for n, revision in revisions.items():
                self.owners[kind + "/" + n][i] = [pkg.key, revision]

    def matches(self, scope, key):
        return (i for i in self.owners.get(key, ()) if scope.contains(i))

    def lookup(self, scope, key):
        values = self.owners.get(key, {})
        matches = self.matches(scope, key)
        if key.startswith(("overrides/", "member/", "provider/")):
            return sorted({name for i in matches for name in values[i]})
        if key == "overlap":
            owners = [values[i] for i in sorted(matches)]
            return owners if len(owners) > 1 else []
        if key.startswith("native/") and len(values) > 1:
            facts = [values[i] for i in matches]
            return next((v for v in facts if v[1] is not None), next(iter(facts), None))
        if key == "vocabulary":
            return [[self.packages[i].identity, values[i]] for i in sorted(matches)]
        return next((values[i] for i in matches), None)

    def imports(self, scope, keys):
        pending = [self.scopes[d.key].ordinal for d in self.packages[scope.ordinal].dependencies]
        selected = set()
        # A nominal binding belongs to the receiver's defining module. An
        # ordinary specialization or primitive binding belongs to the callee.
        # Importing their declarations brings the applicable bindings too.
        queries = set(keys) | {"vocabulary", "overlap"}
        while queries or pending:
            for key in queries:
                pending.extend(self.matches(scope, key))
            queries.clear()
            while pending:
                i = pending.pop()
                if i not in selected:
                    selected.add(i)
                    queries.update(self.edges[i])
        return [self.packages[i] for i in sorted(selected)]


def binding_keys(name, types):
    """Lookups whose presence can change Core's selected implementation."""
    yield "targets/" + encode([name, types])
    receiver = types[0]
    yield "receivers/" + encode([name, receiver])
    if isinstance(receiver, dict) and "named" in receiver:
        yield "families/" + encode([name, receiver["named"]["name"]])


def member_key(receiver, name):
    return "member/" + encode([receiver, name])


def observations(product, lookup, edges, full, tables=frozenset()):
    names = set(product["reads"])
    used = set(edges)
    # A generic caller can already bind a receiver even if it has no
    # concrete instances in this package. Keep that implementation's
    # obligations and the absence of higher-priority matches.
    probes = {"vocabulary", "overlap"} | {"proc/" + n for n in product["missingCalls"]}
    probes.update("type/" + n for n in product["missingTypes"])
    # Adding a bound interface member can outrank a free procedure, or
    # create a conflict with a method supplied by another interface.
    for receiver, name in product["memberLookups"]:
        # An explicitly bound namespace offers a procedure under its local
        # spelling. The candidate's declared input determines applicability.
        provider = "provider/" + name.partition("<")[0]
        if provider not in probes:
            probes.add(provider)
            used.update(lookup(provider))
        probes.add(member_key(receiver, name))
        if isinstance(receiver, dict) and "named" in receiver and receiver["named"]["args"]:
            probes.add(member_key(receiver["named"]["name"], name))
    probes.update("overrides/" + encode(pair) for pair in product["overrides"])
    for name, types in product["applications"]:
        probes.add("default/" + name)
        for key in binding_keys(name, types):
            probes.add(key)
            if (target := lookup(key)) is not None:
                names.add(target["target"] if key.startswith("families/") else target)
                break
    for _, reads in product["dependencies"]:
        names.update(reads["calls"])
        used.update("type/" + n for n in reads["records"])
    for name in names:
        use_body = full or name in tables
        used.update(("proc/" + name, "impl/" + name, ("full/" if use_body else "body/") + name))

    used.update(product["logicalUses"])
    observed = {key: value for key in used if (value := lookup(key)) is not None}
    observed.update({key: lookup(key) for key in probes})
    native = {n: value for n in names if (value := lookup("native/" + n)) is not None}
    return observed, native
