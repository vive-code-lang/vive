"""Index shared declarations, project scoped imports and record semantic reads."""
from collections import defaultdict

from .contracts import declaration_label, same_declaration
from .images import admission_bodies, method_targets
from .manifest import encode


def visible_entries(package, index):
    yield from index.items()
    if package.binary:
        # Two embedded providers can compile to identical objects even when
        # their declared widths differ. Source may replace an opaque lookup.
        for row in index["vocabulary"]:
            if not isinstance(row, list):
                continue
            file, words, _ = row
            if words[0] == "table":
                yield "table/" + words[1], row
            elif words[:2] == ["private", "table"]:
                yield "table/" + encode([file, words[2]]), row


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


def import_edges(product, review=None):
    """An opaque call ends at its frame. Open definitions keep their callees."""
    image = product["image"]
    edges = {"type/" + n for n in product["interfaceTypes"]}
    # A reexport may be the only reference to its defining package.
    own = {m["signature"]["name"] for m in image["members"]}
    scopes = [scope for _, scope in product.get("templateBindings", ())]
    scopes.extend(product["logical"].values())
    for module in scopes:
        edges.update("proc/" + n for n in module["core"].values() if n not in own)
        edges.update("proc/" + n for methods in module.get("inherent", {}).values()
                     for n in methods.values() if n not in own)
        edges.update("type/" + n for n in module.get("nominals", {}).values())
        for name in module.get("templates", {}).values():
            key = "template/" + name
            edges.add(key)
            # A pinned reexport reads declarations in nested definition scopes too.
            if review and (form := review(key)):
                owner = "templateScope/" + form["file"]
                if owner not in edges and (scope := review(owner)):
                    edges.add(owner)
                    scopes.append(scope)
                    edges.update("impl/" + n for n in scope["core"].values())
    for name, row in image["methods"]:
        edges.add("proc/" + name)
        edges.add("impl/" + name)
        edges.update("proc/" + n for n in method_targets(row))
    for _, edit in image["residents"]:
        edges.add("proc/" + edit["target"])
    opened = set(admission_bodies(image))
    calls = {n for m in image["members"] if m["signature"]["name"] in opened for n in m["calls"]}
    for name, reads in product["dependencies"]:
        if name in opened:
            calls.update(reads["calls"])
            edges.update("type/" + n for n in reads["records"])
    # An expanded template can call a helper private to its declaring file.
    edges.update(kind + n for n in calls - own for kind in ("proc/", "impl/"))
    return sorted(edges)


class Visibility:
    """Index each declaration once. An import query sees only its own ancestors."""

    def __init__(self, packages, images):
        self.packages, self.images = packages, images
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
        for key, value in visible_entries(pkg, state["index"]):
            if key == "bindings":
                for name, row in value:
                    self.owners["bindings/" + name][i] = row
                    if row["hasDefault"]:
                        self.owners["default/" + name][i] = True
                    for kind in ("targets", "receivers", "families"):
                        for arg, target in row.get(kind, ()):
                            selector = kind + "/" + encode([name, arg])
                            self.owners[selector][i] = target
                    for types, _ in row["targets"]:
                        receiver = None if row["hasDefault"] else types[0]
                        overrides = "overrides/" + encode([name, receiver])
                        self.owners[overrides].setdefault(i, []).append(encode(types))
                continue
            if key == "vocabulary":
                if not value:
                    continue
            else:
                # Every package belongs to the root's closure. Even an unused
                # declaration must agree where two dependency branches meet.
                for j, prior in self.owners.get(key, {}).items():
                    if scope.contains(j):
                        label = declaration_label(self.images.header(pkg), key, value)
                        raise ValueError(f"{pkg.identity} redeclares {label} imported from {self.packages[j].identity}")
                    if not same_declaration(key, value, prior):
                        consumer = next(p for p in self.packages if self.scopes[p.key].contains(i)
                                        and self.scopes[p.key].contains(j))
                        label = declaration_label(self.images.header(pkg), key, value)
                        raise ValueError(f"duplicate visible declaration for {label} in {consumer.identity}. "
                                         f"{self.packages[j].identity} and {pkg.identity} disagree. "
                                         "Use matching builds of their shared dependency.")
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

    def lookup(self, scope, key):
        values = self.owners.get(key, {})
        matches = filter(scope.contains, values)
        if key.startswith("overrides/"):
            return sorted({name for i in matches for name in values[i]})
        if key.startswith("bindings/"):
            return [values[i] for i in sorted(matches)]
        if key == "overlap":
            owners = [values[i] for i in sorted(matches)]
            return owners if len(owners) > 1 else []
        if key == "vocabulary":
            return [[self.packages[i].identity, values[i]] for i in sorted(matches)]
        first = values.get(next(matches, None))
        # Another path to the same worker may retain its effects.
        if first is not None and key.startswith("native/") and first[1] is None:
            return next((values[i] for i in matches if values[i][1] is not None), first)
        return first

    def imports(self, scope, keys, reviewed=()):
        pending = [self.scopes[d.key].ordinal for d in self.packages[scope.ordinal].dependencies]
        pending.extend(self.scopes[key].ordinal for key in reviewed)
        selected = set()
        # A nominal binding belongs to the receiver's defining module. An
        # ordinary specialization or primitive binding belongs to the callee.
        # Importing their declarations brings the applicable bindings too.
        queries = set(keys) | {"vocabulary", "overlap"}
        while queries or pending:
            for key in queries:
                pending.extend(filter(scope.contains, self.owners.get(key, ())))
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


def observations(product, lookup, edges, full, tables=frozenset()):
    names = set(product["reads"])
    used = set(edges)
    # A generic caller can already bind a receiver even if it has no
    # concrete instances in this package. Keep that implementation's
    # obligations and the absence of higher-priority matches.
    probes = {"vocabulary", "overlap"} | {"proc/" + n for n in product["missingCalls"]}
    probes.update("type/" + n for n in product["missingTypes"])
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

    probes.update(product["logicalUses"])
    for key in product["logicalUses"]:
        if key.startswith("bindings/"):
            for row in lookup(key):
                for n in method_targets(row):
                    probes.update(("proc/" + n, "impl/" + n))
    observed = {key: value for key in used if (value := lookup(key)) is not None}
    observed.update({key: lookup(key) for key in probes})
    native = {n: value for n in names if (value := lookup("native/" + n)) is not None}
    return observed, native
