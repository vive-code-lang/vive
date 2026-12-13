"""Preserve draft record selections shadowed by a procedure type parameter."""
from collections import defaultdict

from .edits import fresh
from .templates import NAME, expand_name, parameter_tokens


def _shadowed_fields(files, rows, scopes):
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
    if not reads:
        return
    owner, margin, active = None, 0, set()
    for site, (src, row) in rows.items():
        if src != owner or row[0].column <= margin or site in binders:
            owner = src
            margin, active = row[0].column, binders.get(site, set())
        template = scopes.get(site)
        params = active.union(*template.parameters.values()) if template else active
        if params:
            for t in row:
                names = reads.get((src, t.start))
                if names and not names.isdisjoint(params):
                    yield src, t, names, params, template, arities[src, t.start] == 2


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


def bind_fields(files, rows, scopes):
    """Name the draft's concrete record outside the procedure that shadows it."""
    requests = list(_shadowed_fields(files, rows, scopes))
    if not requests:
        return
    used = {t.text.strip("`") for src in files.values() for t in src.tokens}
    suffixes = "_fields", "_field_values"
    while any(n.endswith(suffixes) for n in used):
        suffixes = tuple(s + "_" for s in suffixes)
    aliases, inputs = set(), {}

    def layout(src, pattern, names, params, pair):
        records = {}
        for name in names:
            site = src.bindings["syntax"].get(name)
            if isinstance(site, str):
                file, line = site.rsplit(":", 1)
                owner, line, _ = src.authored(file, int(line), 1)
                if entry := rows.get(f"{owner}:{line}"):
                    records[name] = entry[1]
        if not records.keys() & params:
            return
        # One record alias supports both forms. A projected table has a fixed width.
        ending = suffixes[1] if pair and records.keys() != names else suffixes[0]
        for name in sorted(names):
            alias = name + ending
            if (src, alias) in aliases:
                continue
            aliases.add((src, alias))
            if name in records:
                row = records[name]
                args = [p if p.isidentifier() and p != name else fresh(used, "Item")
                        for _, p in parameter_tokens([t.text for t in row], row)]
                slots = "<" + ",".join(args) + ">" if args else ""
                definition = f"type {alias}{slots} = {name}{slots}"
            else:
                # A repeated call can select a record in one row and code members in another.
                field = "(member, value)" if pair else "member"
                definition = f"static table {alias} =\n  static for {field} in {name}\n    {field}"
            src.replace(len(src.text), len(src.text), "\n" + definition + "\n")
        return (next(iter(names)) if len(names) == 1 else _symbol(pattern)) + ending

    for src, t, names, params, template, pair in requests:
        raw = NAME.match(src.text, t.start)[0]
        if not template or (raw not in template.inputs and
                            not any(expand_name(raw, bs)[0] for _, _, bs, _ in template.instances)):
            target = layout(src, raw, names, params, pair)
        else:
            choices, given = defaultdict(set), {}
            for call, _, bs, _ in template.instances:
                _, value = expand_name(raw, bs)
                choices[call].update({value} if value in names else names)
            for call, values in choices.items():
                caller, row = rows[call]
                pattern = _layout_argument(caller, row, template, raw) if len(values) > 1 else raw
                if chosen := layout(caller, pattern, values, params, pair):
                    given[call] = chosen
            if not given:
                continue
            key = src, src.template_lines[t.line], raw, frozenset(given.items())
            if key not in inputs:
                inputs[key] = fresh(used, "layout")
            target = template.member(inputs[key], template.supplied_names.get(raw, raw), given)
        if target:
            # Replace the whole selector, including any edits to the old template input.
            src.replace(t.start, t.start + len(raw), lambda _, target=target: target, order=-1)
