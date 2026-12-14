"""Preserve static selectors shadowed by a type or its parameters."""
from collections import defaultdict
from functools import cache
from pathlib import Path

from . import columns
from .edits import fresh
from .templates import NAME, expand_name, parameter_tokens


def _shadowed_fields(files, rows, scopes, catalogs, operands):
    binders, reads = defaultdict(set), defaultdict(set, operands)
    arities = dict.fromkeys(operands, 1)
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
    links = {str(s.path): [r["path"] for r in s.imports] + s.libraries for s in files.values()}

    # A shared draft report includes exports from other clients.
    # Draft selectors could follow even a private transitive file import.
    @cache
    def earlier(caller):
        from .imports import _visible
        return _visible(str(caller.path), dict(caller.bindings["exports"]), links)

    for src in files.values():
        for name, owner in src.hidden_catalogs.items():
            catalogs[src, name] = owner
        for (line, col), (name, site) in src.trace("collection_reads"):
            if not site or not (template := scopes.get(f"{src.path}:{line}")):
                continue
            owner = src.locate(site[0])
            provider = files.get(Path(owner))
            if not provider or provider.bindings["syntax"].get(name) != site:
                continue
            for _, caller, _, _ in template.instances:
                if caller == provider or name not in caller.local_exports:
                    continue
                if owner in caller.dependency_routes.get(name, {}) or owner in earlier(caller).get(name, ()):
                    prior[src, src.offset(line, col)][caller, name] = owner
    return catalogs, prior


def bind_fields(rows, scopes, selections, prefix):
    """Retain each collection in the scope that supplied its name."""
    files, operands = selections.files, selections.operands
    catalogs, prior = _catalogs(files, scopes)
    shadowed = {name for entries in (catalogs, *prior.values()) for _, name in entries}
    requests = list(_shadowed_fields(files, rows, scopes, shadowed, operands))
    selected = set()
    if not requests:
        return selected
    used = selections.taken
    suffixes = ("_fields", "_field_values", *(f"_field_values_{n}" for n in range(3, max(r[-1] for r in requests) + 1)))
    while any(n.endswith(suffixes) for n in used):
        suffixes = tuple(s + "_" for s in suffixes)
    aliases, inputs = {}, {}

    def imports(src, names):
        return {name for name in names if (src, name) in owners}

    def layout(src, pattern, names, params, width, before):
        imported = imports(src, names)
        records = {}
        for name in names:
            site = src.bindings["syntax"].get(name)
            if isinstance(site, str):
                file, line = site.rsplit(":", 1)
                owner, line, _ = src.authored(file, int(line), 1)
                if entry := rows.get(f"{owner}:{line}"):
                    records[name] = entry[1]
        if not (records.keys() & params or imported):
            return
        # One record alias supports both forms. A projected table has a fixed width.
        ending = suffixes[0] if names <= records.keys() | imported else suffixes[width - 1]
        for name in sorted(names):
            alias = name + ending
            if name in imported:
                issuer = owners[src, name]
                target = src.private_codes.get((name, issuer), name)
                member = target, issuer
                if target != name and len(names) == 1:
                    if src.catalog_aliases.get(target, member) == member:
                        return target
                    for key, binding in src.catalog_aliases.items():
                        if binding == member:
                            return key
                src.catalog_aliases[alias] = member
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

    def scoped(pattern, scope):
        # Preserve the caller's prefix in cells and defaults that keep their name.
        if scope is template and "{" in pattern and pattern.startswith(t.text):
            if head := prefix(src, template, position):
                return head + pattern[len(t.text):]
        return pattern

    def choose(src, raw, template, names, params, width, before, named=False):
        # A type selection leaves the provider's codes in scope. A newly
        # emitted table of the same name needs the earlier binding explicitly.
        external = named and raw not in src.local_exports
        literal = external or before and template and any(
            owners[c, name] != str(src.path) or name in c.local_exports
            for _, c, _, _ in template.instances for name in imports(c, names))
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
            elif external and raw in caller.bindings["syntax"]:
                given[call] = raw
        if given:
            key = id(template), raw, frozenset(given.items())
            if key not in inputs:
                inputs[key] = fresh(used, raw + "_catalog" if named else "layout")
            default = template.supplied_names.get(raw, raw)
            if choices.keys() - given.keys():
                default = scoped(default, template)
            return template.member(inputs[key], default, given)

    def expose(src, template, names):
        if not template:
            return
        names = names - src.local_exports
        template.share(names)
        for call, caller, _, _ in template.instances:
            supplied = names.intersection(caller.bindings["syntax"])
            caller.bindings["used"].extend(sorted(supplied))
            for key in supplied - template.bound:
                template.selection_uses.setdefault(key, set()).add(call)

    def follow(index, raw, from_cell=False):
        # A list may use each authored spelling to name a worker as well
        # as select a catalog. Carry the chosen binding beside it.
        ts = src.tokens
        loops = [s for s in reversed(src.selectors) if s["first"] <= index < s["stop"]]
        loop, field = next(((s, key) for s in loops for key in s["fields"]
                            if key == raw or "{" + key + "}" in raw), (None, None))
        if not loop:
            values = names
            if from_cell:
                actuals = [bs for _, _, bs, _ in template.instances] if template else [{}]
                values = names.intersection(expand_name(raw, bs)[1] for bs in actuals)
            if values:
                return choose(src, raw, template, values, params, width, before)
            return
        symbols = {k for outer in loops if outer["head"] < loop["head"] for k in outer["fields"]}
        if template:
            symbols.update(template.bound)
        outer = {k: _symbol(k) for k in symbols}
        if not loop["cells"]:
            if not template and imports(src, names) == names:
                return choose(src, raw, template, names, params, width, before)
            keys = {n: choose(src, n, template, {n}, params, width, before, named=True) for n in sorted(names)}
            if not any(keys.values()):
                return
            expose(src, template, {n for n, role in keys.items() if not role})
            # Only a literal prefix can be common to every selected name.
            match = expand_name(raw, outer | {k: _symbol(k) for k in loop["fields"]})[1]
            return selections.select(src, loop, match, {n: owner or n for n, owner in keys.items()})
        col = loop["fields"].index(field)
        entries = []
        for row in loop["cells"]:
            cells = {key: src.text[ts[a].start:ts[b].end] for key, (a, b) in zip(loop["fields"], row)}
            first = row[col][0]
            cell = cells[field]
            if raw not in (field, "{" + field + "}"):
                values = {k: outer.get(v, v) for k, v in cells.items()}
                cell = expand_name(raw, outer | values)[1]
            entries.append((cell, follow(first, cell, from_cell=True)))
        if not any(book for _, book in entries):
            return
        if template:
            cells = {cell for cell, book in entries if book not in template.fallbacks
                     or template.callers - template.fallbacks[book][1].keys()}
            for key, (earlier, token) in reversed(template.default_sources.items()):
                if key in cells:
                    cells.add(earlier or token.text)
            expose(src, template, cells & names)
        if len(entries) == 1:
            return entries[0][1]
        values = [book or scoped(cell, template) for cell, book in entries]
        return columns.add(src, loop, fresh(used, field + "_catalog"), values)

    for src, t, names, params, template, width in requests:
        owners = catalogs | prior.get((src, t.start), {})
        raw = NAME.match(src.text, t.start)[0]
        # Pass a composed prefix once when each hidden import can keep its
        # name beside the selected type. A table emitted here takes that role.
        literal = names == {raw} and (not template or raw in template.inputs)
        composed = t.text.isidentifier() and raw.startswith(t.text + "{")
        if names.isdisjoint(params) and (literal or composed):
            callers = {src}
            if template:
                callers.update(c for _, c, _, _ in template.instances)
            reads = [(c, n, (n, owners[c, n])) for c in callers for n in imports(c, names)]
            if reads and all(n in c.bindings["sharedCodes"] and n not in c.local_exports
                             and c.catalog_aliases.get(n, member) == member for c, n, member in reads):
                for c, n, member in reads:
                    c.catalog_aliases[n] = member
                continue
        before = t.line if (src, t.start) in operands else None
        position = src.tokens.index(t)
        target = follow(position, raw)
        if target:
            # The selected owner consumes the whole operand, including its prefix.
            selected.add((src, t.start))
            src.replace(t.start, t.start + len(raw), target)
    for (src, _), (at, definition) in aliases.items():
        src.replace(at, at, "\n" + definition + "\n", order=-1)
    return selected
