"""Preserve static selectors shadowed by a type or its parameters."""
from collections import defaultdict
from functools import cache
from pathlib import Path

from .edits import fresh
from .templates import NAME, expand_name, parameter_tokens


def _shadowed_fields(files, rows, scopes, catalogs):
    binders, reads = defaultdict(set), defaultdict(set)
    arities = {}
    for src in files.values():
        for p in src.signatures:
            if p["type_params"] and (d := p["declaration"]):
                binders[f"{d['file']}:{d['line']}"].update(p["type_params"])
        for s in src.selectors:
            pos = src.tokens[s["selector"]].start
            if pos not in src.static_lists:
                arities[src, pos] = len(s["fields"])
        for pos, (_, name) in src.trace("syntax_read"):
            if (src, pos) in arities:
                reads[src, pos].add(name)
        if catalogs:
            for (line, col), (name, _) in src.trace("collection_reads"):
                if (key := (src, src.offset(line, col))) in arities:
                    reads[key].add(name)
    if not reads:
        return
    owner, margin, active = None, 0, set()
    for site, (src, row) in rows.items():
        if src != owner or row[0].column <= margin or site in binders:
            owner = src
            margin, active = row[0].column, binders.get(site, set())
        template = scopes.get(site)
        params = active.union(*template.parameters.values()) if template else active
        if params or catalogs:
            for t in row:
                names = reads.get((src, t.start))
                if names and not names.isdisjoint(params | catalogs):
                    yield src, t, names, params, template, arities[src, t.start]


def _symbol(raw):
    return raw if "{" in raw else "{" + raw + "}"


def _layout_argument(src, row, template, raw):
    # Keep a repeated instantiation symbolic, including forwarded and dependent defaults.
    line = row[0].line
    bindings = {}
    for key, (col, _) in dict(src.trace("template_actuals"))[line]:
        if col is None:
            source = template.default_sources.get(key)
            if source and source[0] in bindings:
                bindings[key] = bindings[source[0]]
        else:
            match = NAME.match(src.text, src.offset(line, col))
            bindings[key] = _symbol(match[0] if match else key)
    return expand_name(raw, bindings)[1]


def _catalogs(files, scopes):
    # A draft import can share its name with a local record. An invocation
    # can also read an imported table while emitting a table of the same name.
    # Only selectors that read the earlier declaration need that import.
    catalogs, prior = {}, defaultdict(dict)
    exports = {src: dict(src.bindings["exports"]) for src in files.values()}
    links = {str(s.path): [r["path"] for r in s.imports] + s.libraries for s in files.values()}

    # A shared draft report includes exports from other clients.
    # Draft selectors could follow even a private transitive file import.
    @cache
    def earlier(caller):
        from .imports import _visible
        return _visible(str(caller.path), exports[caller], links)

    for src in files.values():
        for n in exports[src].get(str(src.path), ()):
            site = src.bindings["syntax"].get(n)
            if isinstance(site, list) and site[0] and site[0] != str(src.path):
                catalogs[src, n] = site[0]
        for (line, col), (name, site) in src.trace("collection_reads"):
            if not site or not (template := scopes.get(f"{src.path}:{line}")):
                continue
            owner = src.locate(site[0])
            provider = files.get(Path(owner))
            if not provider or provider.bindings["syntax"].get(name) != site:
                continue
            for _, caller, _, _ in template.instances:
                if caller == provider or name not in exports[caller].get(str(caller.path), ()):
                    continue
                if owner in caller.dependency_routes.get(name, {}) or owner in earlier(caller).get(name, ()):
                    prior[src, src.offset(line, col)][caller, name] = owner
    return catalogs, prior


def bind_fields(files, rows, scopes):
    """Retain each collection in the scope that supplied its name."""
    catalogs, prior = _catalogs(files, scopes)
    shadowed = {name for entries in (catalogs, *prior.values()) for _, name in entries}
    requests = list(_shadowed_fields(files, rows, scopes, shadowed))
    if not requests:
        return
    used = {t.text.strip("`") for src in files.values() for t in src.tokens}
    suffixes = ("_fields", "_field_values", *(f"_field_values_{n}" for n in range(3, max(r[-1] for r in requests) + 1)))
    while any(n.endswith(suffixes) for n in used):
        suffixes = tuple(s + "_" for s in suffixes)
    aliases, inputs = {}, {}

    def imports(src, names):
        return {name for name in names if (src, name) in owners}

    def layout(src, pattern, names, params, width, before, ending=None):
        imported = imports(src, names)
        records = {}
        for name in names:
            site = src.bindings["syntax"].get(name)
            if isinstance(site, str):
                file, line = site.rsplit(":", 1)
                owner, line, _ = src.authored(file, int(line), 1)
                if entry := rows.get(f"{owner}:{line}"):
                    records[name] = entry[1]
        if not (ending or records.keys() & params or imported):
            return
        # One record alias supports both forms. A projected table has a fixed width.
        if ending is None:
            ending = suffixes[0] if names <= records.keys() | imported else suffixes[width - 1]
        for name in sorted(names):
            alias = name + ending
            if name in imported:
                src.catalog_aliases[alias] = name, owners[src, name]
                continue
            at = len(src.text)
            if before and name not in records:
                at = next(t.start for t in reversed(src.tokens) if t.line <= before and t.column == 1)
            if earlier := aliases.get((src, alias)):
                aliases[src, alias] = min(at, earlier[0]), earlier[1]
                continue
            if name in records:
                row = records[name]
                args = [p if p.isidentifier() and p != name else fresh(used, "Item")
                        for _, p in parameter_tokens([t.text for t in row], row)]
                slots = "<" + ",".join(args) + ">" if args else ""
                definition = f"type {alias}{slots} = {name}{slots}"
            else:
                # A repeated call can select a record in one row and code members in another.
                src.bindings["used"].append(name)
                cells = ["member", "value", *(f"column{i}" for i in range(2, width))]
                field = "member" if width == 1 else f"({', '.join(cells)})"
                definition = f"static table {alias} =\n  static for {field} in {name}\n    {field}"
            aliases[src, alias] = at, definition
        return (next(iter(names)) if len(names) == 1 else _symbol(pattern)) + ending

    def choose(src, raw, template, names, params, width, before):
        literal = before and template and raw in names and any(
            imports(c, names) for _, c, _, _ in template.instances)
        if not template or (not literal and raw not in template.inputs and
                            not any(expand_name(raw, bs)[0] for _, _, bs, _ in template.instances)):
            return layout(src, raw, names, params, width, before)
        choices, given = defaultdict(set), {}
        for call, _, bs, _ in template.instances:
            _, value = expand_name(raw, bs)
            choices[call].update({value} if value in names else names)
        for call, values in choices.items():
            caller, row = rows[call]
            parent = scopes.get(call)
            pattern = _layout_argument(caller, row, template, raw) if parent or len(values) > 1 else raw
            if parent and pattern.startswith("{") and pattern.endswith("}") and pattern[1:-1] in parent.bound:
                pattern = pattern[1:-1]
            if chosen := choose(caller, pattern, parent, values, params, width, row[0].line if before else None):
                given[call] = chosen
        if given:
            key = id(template), raw, frozenset(given.items())
            if key not in inputs:
                inputs[key] = fresh(used, "layout")
            return template.member(inputs[key], template.supplied_names.get(raw, raw), given)

    def sources(src, index, raw):
        # Trace nested list cells to the literals or formals they forward.
        for loop in reversed(src.selectors):
            if loop["first"] <= index < loop["stop"] and raw in loop["fields"]:
                col = loop["fields"].index(raw)
                names = set()
                for row in loop["cells"]:
                    pos = row[col][0]
                    cell = src.tokens[pos].text
                    names.update(sources(src, pos, cell) or {cell})
                return names
        return set()

    def inner_loop(src, t, raw, template, width):
        # A list in a template can mix a caller's catalog with a type.
        # Make the selector follow each cell through a common alias suffix.
        cells = sources(src, src.tokens.index(t), raw)
        if not cells:
            return
        uses, first = defaultdict(set), {}
        for pos, ((path, _), name) in src.trace("syntax_read"):
            if pos == t.start and (caller := files.get(Path(src.locate(path)))):
                uses[caller].add(name)
        for path, (line, (at, bindings)) in src.trace("selector_use"):
            if line == t.line and (caller := files.get(Path(src.locate(path)))):
                uses[caller].add(expand_name(raw, dict(bindings))[1])
                first[caller] = min(at, first.get(caller, at))
        if not any(imports(caller, names) for caller, names in uses.items()):
            return
        ending = suffixes[width - 1]
        values = set()
        for caller, names in uses.items():
            layout(caller, raw, names, set(), width, first.get(caller), ending)
            values.update(names)
        # Defaults refer to earlier formals. Keep the supplying call's
        # scope even if another caller can use the provider's spelling.
        for key, (earlier, token) in reversed(template.default_sources.items()):
            if key in cells:
                cells.add(earlier or token.text)
        names = cells & values
        template.share(names)
        for call, caller, _, _ in template.instances:
            for key in (names & uses[caller]) - template.bound:
                template.selection_uses.setdefault(key, set()).add(call)
        return _symbol(raw) + ending

    for src, t, names, params, template, width in requests:
        owners = catalogs | prior.get((src, t.start), {})
        raw = NAME.match(src.text, t.start)[0]
        before = t.line if any(line == t.line for (line, _), _ in src.trace("collection_reads")) else None
        target = choose(src, raw, template, names, params, width, before)
        if not target and template:
            target = inner_loop(src, t, raw, template, width)
        if target:
            # Replace the whole selector, including any edits to the old template input.
            src.replace(t.start, t.start + len(raw), lambda _, target=target: target, order=-1)
    for (src, _), (at, definition) in aliases.items():
        src.replace(at, at, "\n" + definition + "\n", order=-1)
