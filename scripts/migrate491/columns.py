"""Retain the schema owners and integer values selected by draft static rows."""
from collections import defaultdict


def _alias(src, name, kind):
    alias = name + "_" + kind
    while alias in src.text:
        alias += "_"
    return alias


def _target(value, names, use, width):
    if width is None:
        return names.get((use, value), value)
    if (use, value + ".bits") in names:
        value = names[use, value + ".bits"]
    elif (use, value) in names:
        value = names[use, value]
    elif value in ("true", "false"):
        value = "1" if value == "true" else "0"
    elif not value[0].isdigit():
        return value + ".bits"
    if value.startswith("-"):
        # Parentheses forced a signed operand before reading its word encoding.
        return f"word({(1 << 64) + int(value)})"
    return f"{width}({value})" if width else value


def _integer_targets(src, form, original, names, select, width):
    if "uses" in form:
        return [_target(v, names, u, width) for v, u in zip(original, form["uses"])]
    # A lexical list can still contain T.max for several actual types.
    # Choose the encoding first, so even its signedness can vary per use.
    uses = defaultdict(set)
    for use, member in names:
        uses[member].add(use)
    targets, requests = {}, {}
    for value in dict.fromkeys(original):
        owners = uses[value] | uses[value + ".bits"] if width is not None else uses[value]
        choices = {u: {_target(value, names, u, width)} for u in owners or [None]}
        values = set().union(*choices.values())
        if len(values) == 1:
            targets[value] = values.pop()
        else:
            requests[value] = src.tokens[form["selector"]].start, "integer_cell", choices
    targets.update(select(src, requests))
    return [targets.get(v, v) for v in original]


def _column(src, form, field, choices, forwarded, kind, renamed, project):
    tokens = src.tokens
    binding = form["fields"][field]
    name = binding.strip("{}")

    def occurs(i):
        return tokens[i].text == name and (binding == name or tokens[i-1].text == "{")

    sites = {i for i in choices if form["first"] <= i < form["stop"] and occurs(i)}
    ref = form["selector"], binding
    needs_alias = ref in forwarded
    names = forwarded.pop(ref, {})
    if not sites and not needs_alias:
        return
    for i in sites:
        names.update(choices.pop(i))
    rows, cells = form["rows"], form["cells"]
    original = ([r[field] for r in rows] if rows else
                [src.text[tokens[a].start:tokens[b].end] for a, b in (r[field] for r in cells)])
    # A code label or generated name still needs the original spelling.
    split = needs_alias or any(occurs(i) and i not in sites and i not in renamed
                               for i in range(form["first"], form["stop"]))
    qualified = project(form, original, names) if project else [names.get(v, v) for v in original]
    # Draft lists and symbolic tables see outer bindings. Code and record
    # members are literal. Preserve a second path when a label is still used.
    if form["contextual"]:
        outer = {}
        for p in src.column_inputs:
            if p["first"] <= form["selector"] < p["stop"]:
                for key in p["fields"]:
                    ref = (p["selector"], key)
                    outer[key] = outer["{" + key.strip("{}") + "}"] = ref
        for j, v in enumerate(original):
            if v not in outer:
                continue
            if split or rows:
                forwarded.setdefault(outer[v], {}).update(names)
                qualified[j] = _alias(src, v.strip("{}"), kind)
            else:
                site = cells[j][field][0] + int(v.startswith("{"))
                choices.setdefault(site, {}).update(names)
                qualified[j] = v
    if not needs_alias and qualified == original:
        return
    if split:
        alias = _alias(src, name, kind)
        renamed.update(sites)
        order = form.get("added", 0)
        form["added"] = order + 1
        prev = tokens[form["selector"]-2]
        at = prev.start if prev.text == ")" else prev.end
        src.replace(at, at, (", " if prev.text == ")" else " ") + alias, order)
        for i in sites:
            src.replace(tokens[i].start, tokens[i].end, alias)

    if rows:
        for row, target in zip(rows, qualified):
            if split:
                row.append(target)
            else:
                row[field] = target
        src.static_lists[tokens[form["selector"]].start] = rows
        return
    for row, value, target in zip(cells, original, qualified):
        if split:
            last = row[-1][1]
            following = tokens[last+1].text
            prefix = ", " if following == ")" else " "
            comma = "" if following in (")", "]", ",") else ","
            src.replace(tokens[last].end, tokens[last].end, prefix + target + comma, order)
        elif value != target:
            a, b = row[field]
            src.replace(tokens[a].start, tokens[b].end, target)


def _bind(src, choices, kind, renamed, project=None):
    """Resolve inner bindings before outer ones, including inline elements."""
    tokens = src.tokens
    forwarded = {}
    for form in reversed(src.column_inputs):
        if not choices and not forwarded:
            return
        for field in range(len(form["fields"])):
            _column(src, form, field, choices, forwarded, kind, renamed, project)
    for i, names in choices.items():
        t = tokens[i]
        if (target := names.get(t.text, t.text)) != t.text:
            src.replace(t.start, t.end, target)


def integer_operands(src, resolved, select):
    tokens = src.tokens
    indices = {t.start: i for i, t in enumerate(tokens)}

    def atom(pos):
        i = indices.get(pos)
        if i is not None:
            while tokens[i].text in ("(", "{"):
                i += 1
        return i

    roles = defaultdict(set)
    for pos, (ty, (reason, _)) in src.trace("numbers"):
        if reason in ("value", "literal", "storedBits", "shift", "maskedShift", "offset", "amount", "bitInput"):
            roles[atom(pos)].add((pos, ty, reason))
    members = defaultdict(dict)
    for (pos, key), n in resolved.items():
        members[atom(pos)][key] = n
    bits = defaultdict(dict)
    signed, literals, operands = {}, {}, {}
    for i in sorted((roles.keys() | members.keys()) - {None}):
        name = tokens[i].text
        if not any(form["first"] <= i < form["stop"] and
                   (name in form["fields"] or "{" + name + "}" in form["fields"])
                   for form in src.column_inputs):
            continue
        j = i + (2 if tokens[i-1].text == "{" else 1)
        while j < len(tokens) and tokens[j].text == ")":
            j += 1
        values = members[i]
        casts = {r for r in roles[i] if r[2] in ("value", "literal")}
        reasons = {reason for _, _, reason in roles[i]}
        negative = any(n.startswith("-") for n in values.values())
        project = "offset" in reasons or ("storedBits" in reasons and casts)
        if project and [t.text for t in tokens[j:j+2]] == [".", "bits"]:
            # A literal encoding was an immediate, but a place's encoding
            # was a word. A typed shift count also fixed the immediate's width.
            widths = {ty for _, ty, reason in roles[i] if reason == "shift"}
            width = widths.pop() if len(widths) == 1 else ""
            bits[width][i] = values
            src.replace(tokens[j].start, tokens[j+1].end, "")
            for role in roles[i]:
                if role[2] in ("value", "literal", "offset", "amount"):
                    operands[role] = name if negative and role[1] == "i64" else name + ".bits"
                elif role[2] == "bitInput":
                    operands[role] = name
                elif width and role[2] in ("shift", "maskedShift"):
                    operands[role] = None
        elif negative and any(ty == "i64" for _, ty, _ in casts):
            # A signed endpoint can share the same complement with a byte.
            # Preserve the signed width on its row alone.
            signed[i] = {k: f"i64({n})" if n.startswith("-") else n for k, n in values.items()}
            operands.update((role, name) for role in casts if role[1] == "i64")
        elif values:
            literals[i] = values
    renamed = set()

    def bind(choices, kind, width=None):
        _bind(src, choices, kind, renamed,
              lambda form, rows, names: _integer_targets(src, form, rows, names, select, width))

    for width, choices in bits.items():
        bind(choices, "bits_" + width if width else "bits", width)
    bind(signed, "signed")
    bind(literals, "value")
    return operands


def _field_end(tokens, i, spelling, bindings):
    while spelling and i < len(tokens):
        piece = tokens[i].text
        i += 1
        if piece == "{" and i + 1 < len(tokens) and tokens[i + 1].text == "}":
            piece = bindings.get(tokens[i].text, "{" + tokens[i].text + "}")
            i += 2
        elif piece in bindings and spelling.startswith(bindings[piece]):
            piece = bindings[piece]
        if not spelling.startswith(piece):
            return
        spelling = spelling[len(piece):]
    return None if spelling else i


def _schema(tokens, i, fields, literal, bindings):
    """Match selected fields to authored names, types and constants."""
    marker = i - 1
    names = []
    for (field, value), typed in fields:
        name = field.partition(":")[0]
        end = _field_end(tokens, i, name, bindings)
        if end is None:
            return
        label = tokens[i] if end == i + 1 and bindings.get(tokens[i].text) == name else None
        pos = (tokens[end - 1].end, label) if field == name else None
        names.append((pos, typed[len(name):]))
        rest = field[len(name):] + ("=" + value if value is not None else "")
        i = _field_end(tokens, end, rest, bindings)
        if i is None:
            return
    if literal:
        # Without types the draft counted the marker as a member too.
        start = marker
        while start and tokens[start - 1].line == tokens[marker].line:
            start -= 1
        return (((tokens[marker].start, None), "\n" + " " * (tokens[start].column + 1)),)
    return tuple(reversed(names))


def _annotate(src, line, rows):
    if len({tuple(pos for pos, _ in schema) for _, schema in rows}) != 1:
        src.review(src.offset(line), "Split these expansions into declarations with separate column layouts")
        return
    # Omit a type only if its right neighbor supplies it in every expansion.
    suffixes = ()
    for column in zip(*(schema for _, schema in rows)):
        pos = column[0][0]
        following, suffixes = suffixes, tuple(suffix for _, suffix in column)
        if pos is None or suffixes == following:
            continue
        end, label = pos
        if label:
            src.replace(label.start, end, "{" + label.text + "}")
        if len(set(suffixes)) > 1:
            src.column_types[end] = {(*site, suffix[1:]) for (site, _), suffix in zip(rows, suffixes)}
        else:
            suffix = suffixes[0]
            start = end
            if suffix.startswith("\n"):
                while src.text[start - 1] in " \t":
                    start -= 1
            src.replace(start, end, suffix)


def _schemas(src):
    # One template row can expand in files with different lexical selections.
    uses = {}
    for start, (site, (selected, fields)) in src.trace("column_schemas"):
        line = src.position(start)[0]
        literal = line in src.code_blocks and all(":" not in ty for _, ty in fields)
        uses.setdefault(line, []).append((site, selected, literal, fields))
    uses = {line: group for line, group in uses.items() if any(s or lit for _, s, lit, _ in group)}
    if not uses:
        return
    starts = {}
    for i, t in enumerate(src.tokens):
        if t.text == "columns":
            starts.setdefault(t.line, []).append(i + 1)
    for line, group in uses.items():
        rows = []
        for site, _, literal, fields in group:
            file, row = site
            bindings = src.origins[file][row - 1][4] if src.origins.get(file) else {}
            found = {_schema(src.tokens, i, fields, literal, bindings) for i in starts.get(line, ())} - {None}
            if len(found) != 1:
                src.review(src.offset(line), "Write the selected column names and types directly on this schema")
                break
            rows.append((site, found.pop()))
        else:
            _annotate(src, line, rows)


def rewrite(src):
    _schemas(src)
    reads = src.trace("columns")
    if not reads:
        return
    owners = {(worker, byte): group for scope in src.column_scopes for worker, (group, byte) in scope}
    indices = {t.start: i for i, t in enumerate(src.tokens)}
    used = set(src.bindings["used"])
    choices = {}
    for start, (worker, byte) in reads:
        group = owners.get((worker, byte))
        if not group:
            continue
        i = indices.get(start)
        if i is None:
            continue
        tokens = src.tokens[i:i+3]
        head = tokens[0].text
        after = tokens[1].text if len(tokens) > 1 else ""
        # A qualified byte access already distinguishes A.B_x from A_B.x.
        if byte and after == ".":
            continue
        used.add(group)
        if head == group and after == ".":
            continue
        selector = group if group == worker else group + "." + worker[len(group) + 1:]
        if after == "[" or (head == "{" and tokens[2].text == "}"):
            if head == "{":
                i += 1
            choices.setdefault(i, {})[worker] = selector
        elif head == worker and selector != worker:
            src.replace(start, tokens[0].end, selector)
        elif after == "." and head + "_" + tokens[2].text == worker:
            src.replace(start, tokens[2].end, selector)
        elif after == "{" and head.startswith(group + "_"):
            dot = start + len(group)
            src.replace(dot, dot + 1, ".")
    _bind(src, choices, "indexed", set())
    src.bindings["used"] = sorted(used)
