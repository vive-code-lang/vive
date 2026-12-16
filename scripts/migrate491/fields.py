"""Preserve static selectors shadowed by a type or its parameters."""
from collections import defaultdict
from functools import cache
from pathlib import Path

from . import columns
from .edits import fresh
from .templates import NAME, expand_name, parameter_tokens


def _providers(src):
    from .imports import _visible
    # Shared draft reports may include exports from other clients.
    edges = {str(s.path): [r["path"] for r in s.imports] + s.libraries for s in src.files.values()}
    return _visible(str(src.path), dict(src.bindings["exports"]), edges)


def _enclosing(src, index, raw):
    loops = [s for s in reversed(src.selectors) if s["first"] <= index < s["stop"]]
    loop, field = next(((s, key) for s in loops for key in s["fields"]
                        if key == raw or _symbol(key) in raw), (None, None))
    return loops, loop, field


def lexical_rows(src, rows):
    """Resolve catalog reads and row selectors without a checked invocation."""
    products = ("record", "resource", "host", "type")
    providers = cache(_providers)

    @cache
    def lexical(name):
        site = src.bindings["syntax"].get(name)
        if site is not None:
            return isinstance(site, str)
        # A composed default may be the only read of an imported nominal.
        owners = providers(src).get(name, ())
        if len(owners) == 1 and (provider := src.files.get(Path(next(iter(owners))))):
            if any(row[0].column == 1 and row[k + 1].text == name for row, k, _ in provider.declarations(products)):
                return True

    def spellings(index, raw):
        # A row can supply the next table and part of its selected name.
        # Keep those cells together while resolving the name.
        _, loop, _ = _enclosing(src, index, raw)
        if not loop:
            yield raw, {}
            return
        at = loop["head"]
        source = NAME.match(src.text, src.tokens[loop["selector"]].start)
        parents = spellings(at, source[0]) if source else [("", {})]
        for _, parent in parents:
            bindings = defaults | {k: expand_name(v, defaults)[1] for k, v in parent.items()}
            cells = columns.source_rows(src, loop, bindings)
            if not cells:
                yield raw, parent
            for row in cells:
                context = parent | row
                text = expand_name(raw, context)[1]
                for value, before in spellings(at, text):
                    yield value, before | context

    current = None
    for header, row, bindings in rows:
        columns.unobserved(src, row, bindings)
        if not src.selectors:
            continue
        if current is None:
            sites = {src.tokens[s["selector"]].start: s["selector"] for s in src.selectors}
            siblings = {r[0].line: (r[k].text, r[k + 1]) for r, k, _ in src.declarations((*products, "codes", "table"))}
        if header != current:
            current, emitted = header, {}
        defaults = {k: v or (k if k in emitted else "?") for k, v in bindings.items()}
        if pair := siblings.get(row[0].line):
            kind, token = pair
            if symbol := NAME.match(src.text, token.start):
                name = expand_name(symbol[0], defaults)[1]
                if "?" not in name:
                    emitted[name] = kind in products and emitted.get(name, lexical(name)) is not False
        for t in row:
            if t.start not in sites or not (word := NAME.match(src.text, t.start)):
                continue
            names = {cell: expand_name(cell, defaults)[1] for cell, _ in spellings(sites[t.start], word[0])}
            for cell, name in names.items():
                kind = emitted.get(name, lexical(name))
                if kind is not None:
                    src.bindings["used"].append(name)
                    if not kind and (owner := src.hidden_catalogs.get(name)):
                        src.catalog_aliases[name] = src.private_codes.get((name, owner), name), owner
                # A caller can supply an entire selector. Keep that cell
                # unchanged even when another cell names a known product.
                yield t.start, ((str(src.path), cell), bool(kind))


def _shadowed_fields(files, rows, scopes, catalogs, operands):
    reads = defaultdict(set, operands)
    arities = dict.fromkeys(operands, 1)
    choices = defaultdict(set)
    for src in files.values():
        for s in src.selectors:
            pos = src.tokens[s["selector"]].start
            if pos not in src.static_lists:
                arities[src, pos] = len(s["fields"])
        for pos, (_, name) in src.trace("syntax_read"):
            if (src, pos) in arities:
                reads[src, pos].add(name)
        for pos, ((path, _), (name, (width, product))) in src.trace("row_collection"):
            key = src, pos
            arities[key] = width
            choices[key].add(((src.locate(path), name), product))
        for pos, item in src.lexical_rows:
            choices[src, pos].add(item)
    if not reads and not choices:
        return
    for site, (src, row) in rows.items():
        template = scopes.get(site)
        params = set(src.parameter_scopes.get(site, ()))
        if template:
            params.update(template.parameters)
        if params or catalogs or choices:
            for t in row:
                names = reads.get((src, t.start))
                kinds = choices.get((src, t.start), ())
                products = {key for key, product in kinds if product}
                if not products and (selected := src.row_codes.get(t.start)) and selected[0][3] in ("catalog", "expression"):
                    continue  # This checked operand already selects its own catalog.
                if products:
                    names = {name for (_, name), _ in kinds}
                    if len(products) == len(kinds):
                        written = NAME.match(src.text, t.start)
                        end = written.end() if written else t.end
                        src.replace(end, end, "(..)")
                        products = set()
                    elif template:
                        # A literal type exported here may be read in each caller.
                        other = {n for (_, n), field in kinds if not field}
                        products.update((str(src.path), n) for n in names & (src.local_exports - other))
                if names and (products or not names.isdisjoint(params | catalogs)):
                    yield src, t, names, params, template, products, arities[src, t.start]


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
    earlier = cache(_providers)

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
    suffixes = ("_fields", "_field_names", "_field_values", *(f"_field_values_{n}" for n in range(3, max(r[-1] for r in requests) + 1)))
    while any(n.endswith(suffixes) for n in used):
        suffixes = tuple(s + "_" for s in suffixes)
    aliases, inputs = {}, {}

    def imports(src, names):
        return {name for name in names if (src, name) in owners}

    def layout(src, pattern, names, params, width, before, products):
        imported = imports(src, names)
        fields = {name for owner, name in products if owner == str(src.path)}
        records = {}
        for name in names:
            site = src.bindings["syntax"].get(name)
            if isinstance(site, str):
                file, line = site.rsplit(":", 1)
                owner, line, _ = src.authored(file, int(line), 1)
                if entry := rows.get(f"{owner}:{line}"):
                    records[name] = entry[1]
        if len(names) == 1 and names & fields:
            name, = names
            src.bindings["used"].append(name)
            if name in params:
                name = layout(src, pattern, names, params, width, before, ()) or name
            return name + "(..)"
        if not (records.keys() & params or imported or names & fields):
            return
        # One record alias supports both forms. A projected table has a fixed width.
        ending = suffixes[0] if not products and names <= records.keys() | imported else suffixes[width]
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
            if name in records and not products:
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
                selector = name + "(..)" if name in fields else name
                definition = f"static table {alias} =\n  static for {field} in {selector}\n    {field}"
            aliases[src, alias] = at, definition
        return (next(iter(names)) if len(names) == 1 else _symbol(pattern)) + ending

    def scoped(pattern, scope):
        # Preserve the caller's prefix in cells and defaults that keep their name.
        if scope is template and "{" in pattern and pattern.startswith(t.text):
            if head := prefix(src, template, position):
                return head + pattern[len(t.text):]
        return pattern

    def choose(src, raw, template, names, params, width, before, named=False):
        # An unchanged product default can carry its own opening even
        # when another cell of the same column selects a code family.
        if products and template and template.instances and all(
                raw in defaults and (str(c.path), expand_name(raw, bs)[1]) in products
                for _, c, bs, defaults in template.instances):
            return raw + "(..)"
        # A type selection leaves the provider's codes in scope. A newly
        # emitted table of the same name needs the earlier binding explicitly.
        external = raw not in src.local_exports and (named or any(n in names for _, n in products))
        literal = external or before and template and any(
            owners[c, name] != str(src.path) or name in c.local_exports
            for _, c, _, _ in template.instances for name in imports(c, names))
        if not template or (not literal and raw not in template.inputs and
                            not any(expand_name(raw, bs)[0] for _, _, bs, _ in template.instances)):
            return layout(src, raw, names, params, width, before, products)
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
            if products and len(values) > 1:
                # One call runs for several caller rows. Carry the opening
                # with its row so each binder can request its own width.
                key = follow(caller, parent, values, caller.tokens.index(row[0]), pattern)
                if key:
                    given[call] = key
                    continue
            if chosen := choose(caller, pattern, parent, values, params, width, row[0].line if before else None):
                given[call] = chosen
            elif external:
                name = next(iter(values)) if len(values) == 1 else raw
                if name in caller.bindings["syntax"]:
                    given[call] = name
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

    def follow(src, template, names, index, raw, from_cell=False):
        # A list may use each authored spelling to name a worker as well
        # as select a catalog. Carry the chosen binding beside it.
        ts = src.tokens
        loops, loop, field = _enclosing(src, index, raw)
        if not loop:
            values = names
            if from_cell:
                actuals = [bs for _, _, bs, _ in template.instances] if template else [{}]
                supplied = [expand_name(raw, bs) for bs in actuals]
                # A forwarded operand may still name a caller's loop binder.
                if not any(bound and name not in names for bound, name in supplied):
                    values = names.intersection(name for _, name in supplied)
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
            entries.append((cell, follow(src, template, names, first, cell, from_cell=True)))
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

    for src, t, names, params, template, products, width in requests:
        owners = catalogs | prior.get((src, t.start), {})
        raw = NAME.match(src.text, t.start)[0]
        # Pass a composed prefix once when each hidden import can keep its
        # name beside the selected type. A table emitted here takes that role.
        literal = names == {raw} and (not template or raw in template.inputs)
        composed = t.text.isidentifier() and raw.startswith(t.text + "{")
        if not products and names.isdisjoint(params) and (literal or composed):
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
        if t.start in src.varying_selectors and (src, t.start) in operands:
            # The caller supplies a complete list. Rebind its qualified code cells there.
            form = next(s for s in src.selectors if s["selector"] == position)
            links = form.setdefault("catalog_cells", {})
            for selector, (calls, (_, (entries, _))) in src.observed_rows:
                if selector != t:
                    continue
                caller = files[src.path_for(calls[-1][0][0])]
                imported = imports(caller, names)
                for cells in entries:
                    for cell in cells:
                        name, sep, tail = cell.partition("::")
                        if sep and name in imported:
                            alias = layout(caller, name, {name}, set(), 1, None, set())
                            links[caller.path, cell] = alias + sep + tail
            if links:
                continue
        target = follow(src, template, names, position, raw)
        if target:
            # The selected owner consumes the whole operand, including its prefix.
            selected.add((src, t.start))
            src.replace(t.start, t.start + len(raw), target)
    for (src, _), (at, definition) in aliases.items():
        src.replace(at, at, "\n" + definition + "\n", order=-1)
    return selected
