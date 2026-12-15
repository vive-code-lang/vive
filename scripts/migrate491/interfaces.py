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
    rows = [list(group) for _, group in groupby(src.tokens, key=lambda t: t.line)]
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
                yield head, head[-1].end
    else:
        for _, head, body in _blocks(src):
            yield head, (body[-1] if body else head)[-1].end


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
        for head, end in _contracts(src):
            name = head[1].text
            if head[0].text != "interface" or name not in shared:
                continue
            label = dependency_alias(occupied, src.path.stem + "_" + name)
            workers = sorted(s["name"] for s in src.signatures if s["scope"] == "local" and s["public"]
                             and head[0].start <= src.offset(s["declaration"]["line"], s["declaration"]["column"]) < end)
            moves[str(src.path), name] = label, workers
    return moves


def protocol_sites(src):
    """Locate authored protocol declarations, implementations and closures."""
    sites, own = defaultdict(set), set()
    for head, _ in _contracts(src):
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


def select_aliases(src, selection, manifests, selected):
    """Select an interface separately from a same-named type in a dependency."""
    from .edits import fresh

    moves = {(path, name): move for provider in manifests.values() if provider is not selection
             for (path, name), move in provider.interfaces.items() if path in selection.routes.get(name, {})}
    if not moves:
        return
    own, sites = protocol_sites(src)
    occupied = {t.text for t in src.tokens}
    visible = {(s["declaration"]["file"], s["name"]) for s in src.signatures if s["scope"] == "imported"}
    qualified, aliases, workers = set(), {}, {}
    for (path, name), (alias, members) in moves.items():
        module, package = selection.routes[name][path]
        if name in own:
            selected[module].discard(name)
            continue
        if not any((path, worker) in visible for worker in members):
            continue
        calls = [offset for offset, (_, target, _, _, _, protocol) in src.trace("methods")
                 if protocol == name and target.partition("<")[0] in members]
        positions = sites.get(name, ())
        reads = set()
        for line, (col, key) in src.trace("qualified_worker"):
            if key in members:
                file, row, col = src.authored(str(src.path), line, col)
                if file == src.path:
                    reads.add(src.offset(row, col))
        if not (positions or calls or reads):
            continue
        selection.use(package, module)
        local = fresh(occupied, alias)
        selected[module].add(alias if local == alias else f"{alias} as {local}")
        for pos in positions:
            src.replace(pos, pos + len(name), local)
        for pos in calls:
            src.protocol_aliases[pos] = local
        qualified.update(reads)
        aliases[name] = local
        workers.update(dict.fromkeys(members, local))
    if qualified:
        _qualified_aliases(src, qualified, aliases, workers)


def _qualified_aliases(src, positions, aliases, workers):
    """A static row or template input can select different protocols at the same token."""
    from .numbers import instance_arguments, observed_instance
    from .templates import NAME

    selected = defaultdict(set)
    for pos, ((_, index), name) in src.trace("syntax_read"):
        if pos in positions:
            selected[pos, index].add(name)
    requests = {}
    for index, (col, (target, rows)) in src.trace("worker_target"):
        file, line, col = src.authored(str(src.path), index, col)
        if file != src.path or (pos := src.offset(line, col)) not in positions:
            continue
        span = NAME.match(src.text, pos).span()
        _, use = observed_instance(src, str(src.path), index, rows=rows)
        if target in workers:
            choices = {workers[target]}
        else:
            choices = {n for n in selected[pos, index] if n not in aliases and target.startswith(n + "_")}
        _, _, calls = requests.setdefault(span, (pos, "choice_type", defaultdict(set)))
        calls[use].update(choices)
    for span, (_, _, choices) in list(requests.items()):
        name = aliases.get(src.text[slice(*span)])
        if name and all(row == {name} for row in choices.values()):
            src.replace(*span, name)
            del requests[span]
    for span, name in instance_arguments(src, requests, caller_scope=True, unused="_").items():
        src.replace(*span, name)


def borrowed(src, sdk):
    """Use each imported byte protocol's new input roles on its local worker."""
    workers = ("ByteQuery_", "ByteBuilder_", "F32RowWorker_", "F32InputWorker_")
    methods = {s["name"]: p.relative_to(sdk).as_posix() for s in src.signatures
               if s["scope"] == "imported" and s["name"].startswith(workers)
               and (p := Path(s["declaration"]["file"])).is_relative_to(sdk)}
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
    for h in signatures.headers(src):
        if h.name not in providers:
            continue
        member = providers[h.name]
        contract = next(s for s in src.standard(Path("core/std") / methods[member])["signatures"]
                        if s["name"] == member)
        shared = {a["name"] for a, b in zip(local[h.name], contract["parameters"])
                  if a["mode"] == "edit" and b["mode"] == "read"}
        for marker, field in zip(h.tokens, h.tokens[1:]):
            if marker.text == "edit" and field.text in shared:
                src.replace(marker.start, field.start, "")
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
