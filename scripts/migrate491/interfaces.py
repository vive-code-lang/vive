"""Migrate interface names, associated types and implementations of borrowed SDK methods."""
from collections import Counter, defaultdict
from itertools import groupby
from pathlib import Path

from . import signatures


def _arguments(src, protocol, body, implementing):
    fields = [row for row in body if row[0].text == "type"]
    if not fields:
        return
    args = {row[1].text: "".join(t.text for t in row[3:]) if implementing else row[1].text
            for row in fields}
    names = list(args)
    if implementing and len(set(args.values())) > 1:
        # An impl can bind the fields in any order. The imported signatures
        # already carry the defining interface's ordered parameter list.
        workers = {protocol.text + "_" + row[0].text for row in body if row[0].text != "type"}
        orders = {tuple(s["type_params"][1:]) for s in src.signatures
                  if s["name"].rsplit(".", 1)[-1] in workers and s["type_params"][:1] == ["Self"]
                  and set(s["type_params"][1:]) == args.keys()}
        if len(orders) != 1:
            src.review(protocol.start, "order these types as declared by the interface")
            return
        names = orders.pop()
    suffix = "<" + ", ".join(args[n] for n in names) + ">"
    start, end = protocol.start, protocol.end
    src.replace(start, end, lambda render: render(start, end) + suffix)
    for row in fields:
        left, right = row[0].start, row[-1].end
        if not src.braced and src.text[right:right + 1] == "\n":
            left, right = src.offset(row[0].line), right + 1
        src.replace(left, right, "")


def _members(src, head, body):
    implementing = head[0].text == "impl"
    name = (next(i for i, t in enumerate(head) if t.text == "for") - 1) if implementing else 1
    _arguments(src, head[name], body, implementing)
    if implementing:
        return
    choices = signatures._selections(src) if src.braced else {}
    for row in body:
        if row[0].text == "type":
            continue
        explicit = row[0].text == "fn"
        if not explicit:
            src.replace(row[0].start, row[0].start, "fn ")
        if src.braced:
            spelling = row[int(explicit)]
            selected = choices.get(spelling.start, set())
            signatures._result(src, signatures.Header("method", spelling.text, False, False,
                                                       row, [], selected))


def braced(src, tokens):
    first = int(tokens[0].text in ("private", "pub"))
    start = next(i for i, t in enumerate(tokens) if t.text == "{")
    end = -2 if tokens[-1].text == ";" else -1
    body = [list(group) for member, group in groupby(tokens[start + 1:end], key=lambda t: t.text != ";")
            if member]
    _members(src, tokens[first:start], body)


def _closed(src, head, body, indent):
    kind, name, _, *contract = head
    for row in body:
        depth = 0
        for i, token in enumerate(row):
            depth += token.text.count("<") - token.text.count(">")
            if depth == 0 and token.text == ":":
                src.replace(token.start, token.start, " value")
            elif depth == 0 and token.text in (",", ";"):
                src.replace(token.start, token.end, " | " if i + 1 < len(row) else "")
    end = src.text.find("\n", body[-1][-1].end)
    if end < 0:
        end = len(src.text)

    def variant(render):
        target = render(name.start, name.end)
        spec = render(contract[0].start, contract[-1].end)
        cases = render(contract[-1].end, end)
        return f"variant {target}{cases}\n{indent}impl {spec} for {target}"

    src.replace(kind.start, end, variant)


def _blocks(src):
    rows = list(src.rows.values())
    i = 0
    while i < len(rows):
        first = rows[i][0]
        head = rows[i][int(first.text in ("pub", "private")):]
        i += 1
        if len(head) < 2 or head[0].text not in ("interface", "dynamic", "impl") or head[1].text == ":":
            continue
        start = i
        while i < len(rows) and rows[i][0].column > first.column:
            i += 1
        yield first, head, rows[start:i]


def _contracts(src):
    if src.braced:
        from .braced import declarations
        for row in declarations(src.tokens):
            head = row[int(row[0].text in ("pub", "private")):]
            if head[0].text in ("interface", "impl", "dynamic"):
                yield head
    else:
        for _, head, _ in _blocks(src):
            yield head


def _public_interfaces(src, names):
    members = defaultdict(set)
    for worker, protocol in src.bindings["protocols"]:
        if protocol in names:
            members[protocol].add(worker)
    for name in sorted(members):
        yield name, sorted(members[name])


def public_aliases(files, manifest):
    """Keep the type's public name when another file published an interface by that name."""
    from .packages import dependency_alias

    sources = [s for s in files.values() if not s.adapter and getattr(s, "manifest", None) == manifest]
    names = Counter((s.module_prefix, n) for s in sources for n in s.local_exports)
    occupied = {n for _, n in names}
    moves = {}
    for src in sources:
        shared = {n for n in src.local_exports if names[src.module_prefix, n] > 1}
        if not shared:
            continue
        for name, workers in _public_interfaces(src, shared):
            label = dependency_alias(occupied, src.path.stem + "_" + name)
            moves[str(src.path), name] = label, workers
    return moves


def protocol_sites(src):
    """Locate authored protocol declarations, implementations and closures."""
    sites = defaultdict(set)
    own = {name for _, name in src.bindings["protocols"]}
    for head in _contracts(src):
        if head[0].text == "interface":
            own.add(head[1].text)
            continue
        if head[0].text == "impl":
            target = head[next(i for i, t in enumerate(head) if t.text == "for") - 1]
        elif head[0].text == "dynamic" and len(head) > 3 and head[2].text == "=":
            target = head[3]
        else:
            continue
        sites[target.text].add(target.start)
    closures = {pos for pos, _ in src.trace("worker")}
    for place, colon, ty in zip(src.tokens, src.tokens[1:], src.tokens[2:]):
        if place.start in closures and colon.text == ":":
            sites[ty.text].add(ty.start)
    return own, sites


def _qualified(src):
    # Skipped rows retain their original indentation, even when other rows
    # of the same loop selected the call and recorded a reduced column.
    for kind in ("qualified_worker", "skipped_member"):
        for line, (col, (target, (owner, rows))) in src.trace(kind):
            at = src.authored(str(src.path), line, col, dedented=kind == "qualified_worker")
            yield at, line, target, owner, rows


def _select_aliases(src, manifests):
    """Keep the imported interface distinct from a public type or a private interface."""
    from .edits import fresh

    selection = manifests[src.manifest] if manifests else None
    routes = selection.routes if selection else {}
    moves = {(path, name): move for provider in manifests.values() if provider is not selection
             for (path, name), move in provider.interfaces.items() if path in routes.get(name, {})}
    owners = defaultdict(set)
    for path, names in src.bindings["exports"]:
        for n in names:
            owners[n].add(path)
    for n in src.private_types | {name for _, name in src.bindings["protocols"]}:
        owners[n].add(str(src.path))
    visible = {(s["declaration"]["file"], s["name"]) for s in src.signatures if s["scope"] == "imported"}
    protocols = {}
    for path in sorted({p for p, _ in visible}):
        if provider := src.files.get(Path(path)):
            for name, members in _public_interfaces(provider, provider.local_exports):
                if any((path, worker) in visible for worker in members):
                    protocols[path, name] = members
                    owners[name].add(path)
    for (path, name), members in protocols.items():
        if len(owners[name]) > 1:
            moves.setdefault((path, name), (name, members))
    if not moves:
        return {}
    own, sites = protocol_sites(src)
    occupied = src.spellings | owners.keys()
    declared = {s["name"] for s in src.signatures if s["scope"] == "local"}
    qualified = {key for key, _ in src.method_imports} | {key for _, _, key, _, _ in _qualified(src)}
    workers = {}
    for (path, name), (alias, members) in moves.items():
        route = routes.get(name, {}).get(path)
        if route and name in owners and owners[name] != {path}:
            src.dependency_imports[route[0]].discard(name)
        # A private interface shadows only the workers it declares.
        members = [worker for worker in members if worker not in declared]
        if not any((path, worker) in visible for worker in members):
            continue
        calls = [offset for offset, (_, target, _, _, _, protocol) in src.trace("methods")
                 if protocol == name and target.partition("<")[0] in members]
        positions = () if name in own else sites.get(name, ())
        if not (positions or calls or qualified.intersection(members)):
            continue
        local = fresh(occupied, alias)
        if route:
            module, package = route
            selection.use(package, module)
            src.dependency_imports[module].add(alias if local == alias else f"{alias} as {local}")
        else:
            src.catalog_aliases[local] = name, path
        for pos in positions:
            src.replace(pos, pos + len(name), local)
        for pos in calls:
            src.protocol_aliases[pos] = local
        workers.update(dict.fromkeys(members, (name, local)))
    return workers


def qualified_aliases(files, manifests):
    """Give a shared template the protocol selected in each calling file."""
    from .numbers import instance_arguments, observed_instance
    from .templates import NAME

    workers = {src: _select_aliases(src, manifests) for src in files.values() if not manifests or not src.adapter}
    scopes = {path: {s["name"]: s["declaration"]["file"] for s in src.signatures}
              for path, src in files.items()}
    changed = set()
    for src in files.values():
        aliases = workers.get(src, {})
        for (key, label), (owner, method) in src.method_imports.items():
            name = aliases[key][1] if key in aliases else owner
            src.bindings["used"].append(name)
            suffix = "" if label == method else " as " + label
            src.selected_methods.add(f"{name}.{method}{suffix}")
        for at, _, key, _, rows in _qualified(src):
            body = at[0]
            if body not in files:
                continue
            origin = scopes[src.path].get(key)
            # A literal qualifier can already be an explicit template input.
            # A name selected inside the provider's table needs the caller's scope.
            foreign = rows and body != src.path and origin and (
                origin == str(src.path) or scopes[body].get(key) != origin)
            if key in aliases or foreign:
                changed.add(at)
    if not changed:
        return
    requests = defaultdict(dict)
    for src in files.values():
        aliases = workers.get(src, {})
        for at, line, key, owner, rows in _qualified(src):
            if at not in changed:
                continue
            provider = files[at[0]]
            pos = provider.offset(*at[1:])
            span = NAME.match(provider.text, pos).span()
            _, use = observed_instance(src, str(src.path), line, rows=rows)
            _, _, calls = requests[provider].setdefault(span, (pos, "selected_interface", defaultdict(set)))
            calls[use].add(aliases[key][1] if key in aliases else owner)

    for src, inputs in requests.items():
        aliases = set(workers.get(src, {}).values())
        for span, (_, _, choices) in list(inputs.items()):
            names = set.union(*choices.values())
            if len(names) == 1:
                name = names.pop()
                if (src.text[slice(*span)], name) in aliases:
                    src.replace(*span, name)
                    del inputs[span]
        for span, name in instance_arguments(src, inputs, caller_scope=True, unused="_").items():
            src.replace(*span, name)


def borrowed(src):
    """Use each imported byte protocol's new input roles on its local worker."""
    workers = ("ByteQuery_", "ByteBuilder_", "F32RowWorker_", "F32InputWorker_")
    methods = {s["name"]: module for s in src.signatures
               if s["scope"] == "imported" and s["name"].startswith(workers)
               and (module := src.bundled(s["declaration"]["file"]))}
    if not methods:
        return {}, {}
    local = {s["name"]: s["parameters"] for s in src.signatures if s["scope"] == "local"}
    providers = {}
    for _, head, body in _blocks(src):
        if head[0].text != "impl":
            continue
        for row in body:
            member = head[1].text + "_" + row[0].text
            if member in methods and len(row) >= 3 and row[1].text == "=" and row[2].text in local:
                providers[row[2].text] = member
    if not providers:
        return methods, providers
    # A default can supply edit to any member of a compact input group.
    inherited = {}
    for pos, (_, (_, _, _, roles)) in src.trace("shared_roles"):
        if (i := src.token_index.get(pos)) is not None:
            previous = None
            for t, (name, _, mode, _) in zip(src.tokens[i:i + len(roles)], roles):
                if t.text == name and mode == "edit":
                    inherited[t.start] = previous
                previous = name
    for h in signatures.headers(src):
        if h.name not in providers:
            continue
        member = providers[h.name]
        contract = next(s for s in src.standard(Path("core/std") / methods[member])["signatures"]
                        if s["name"] == member)
        shared = {a["name"] for a, b in zip(local[h.name], contract["parameters"])
                  if a["mode"] == "edit" and b["mode"] == "read"}
        commas = set().union(*(s.commas for s in h.selections))
        for i, field in enumerate(h.tokens[1:], 1):
            if field.text not in shared:
                continue
            marker = h.tokens[i - 1]
            if marker.text == "edit":
                if marker.start in commas:
                    end = h.tokens[i - 2].end
                    src.replace(end, end, ",")
                src.replace(marker.start, field.start, "view " if field.start in inherited else "")
            elif field.start in inherited and inherited[field.start] not in shared:
                if inherited[field.start]:
                    src.replace(marker.end, marker.end, ",")
                src.replace(field.start, field.start, "view ")
    return methods, providers


def rewrite(src):
    for first, head, body in _blocks(src):
        if first.text == "private":
            src.replace(first.start, head[0].start, "")
        elif first.text != "pub" and head[0].text != "impl":
            src.replace(first.start, first.start, "pub ")
        if head[0].text == "dynamic" and len(head) > 2 and head[2].text == "=":
            if body:
                _closed(src, head, body, src.text[src.offset(first.line):first.start])
        else:
            _members(src, head, body)
