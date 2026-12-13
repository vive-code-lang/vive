"""Select schema owners before the migration binds file and package imports."""
from .templates import defaults


def _alias(src, name):
    alias = name + "_indexed"
    while alias in src.text:
        alias += "_"
    return alias


def _column(src, form, field, choices, forwarded):
    tokens = src.tokens
    binding = form["fields"][field]
    name = binding.strip("{}")

    def occurs(i):
        return tokens[i].text == name and (binding == name or tokens[i-1].text == "{")

    sites = {i for i in choices if form["first"] <= i < form["stop"] and occurs(i)}
    names = forwarded.pop((form["selector"], binding), {})
    needs_alias = bool(names)
    if not sites and not needs_alias:
        return
    for i in sites:
        names.update(choices.pop(i))
    rows, cells = form["rows"], form["cells"]
    if rows:
        values = [r[field] for r in rows]
    else:
        values = [src.text[tokens[a].start:tokens[b].end] for a, b in (r[field] for r in cells)]
    # A code label or generated name still needs the original spelling.
    split = needs_alias or any(occurs(i) and i not in sites for i in range(form["first"], form["stop"]))
    qualified = [names.get(v, v) for v in values]
    # Draft lists and symbolic tables see outer bindings. Code and record
    # members are literal. Preserve a second path when a label is still used.
    if form["contextual"]:
        outer = {}
        for p in src.column_inputs:
            if p["first"] <= form["selector"] < p["stop"]:
                for key in p["fields"]:
                    ref = (p["selector"], key)
                    outer[key] = outer["{" + key.strip("{}") + "}"] = ref
        for j, v in enumerate(values):
            if v not in outer:
                continue
            if split or rows:
                forwarded.setdefault(outer[v], {}).update(names)
                qualified[j] = _alias(src, v.strip("{}"))
            else:
                site = cells[j][field][0] + int(v.startswith("{"))
                choices.setdefault(site, {}).update(names)
                qualified[j] = v
    if not needs_alias and qualified == values:
        return
    if split:
        alias = _alias(src, name)
        prev = tokens[form["selector"]-2]
        at = prev.start if prev.text == ")" else prev.end
        src.replace(at, at, (", " if prev.text == ")" else " ") + alias, field)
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
    for row, value, target in zip(cells, values, qualified):
        if split:
            last = row[-1][1]
            following = tokens[last+1].text
            prefix = ", " if following == ")" else " "
            comma = "" if following in (")", "]", ",") else ","
            src.replace(tokens[last].end, tokens[last].end, prefix + target + comma, field)
        elif value != target:
            a, b = row[field]
            src.replace(tokens[a].start, tokens[b].end, target)


def _bind(src, choices):
    """Resolve inner bindings before outer ones, including inline elements."""
    tokens = src.tokens
    forwarded = {}
    for form in reversed(src.column_inputs):
        if not choices and not forwarded:
            return
        for field in range(len(form["fields"])):
            _column(src, form, field, choices, forwarded)
    for i, names in choices.items():
        for t in defaults(tokens, i, tokens[i].text) or (tokens[i],):
            if (target := names.get(t.text, t.text)) != t.text:
                src.replace(t.start, t.end, target)


def _schema_edits(tokens, i, fields, literal):
    """Locate draft fields, then preserve their types from right to left."""
    marker = i - 1
    names = []
    for (field, value), typed in fields:
        spelling = field + ("=" + value if value is not None else "")
        first = i
        while i < len(tokens) and spelling.startswith(tokens[i].text):
            spelling = spelling[len(tokens[i].text):]
            i += 1
        if spelling:
            return
        names.append((tokens[first], field, typed))
    if literal:
        # Without types the draft counted the marker as a member too.
        start = marker
        while start and tokens[start - 1].line == tokens[marker].line:
            start -= 1
        return ((tokens[marker].start, "\n" + " " * (tokens[start].column + 1)),)
    edits = []
    following = ""
    for name, field, typed in reversed(names):
        suffix = typed[len(name.text):]
        if field == name.text and suffix != following:
            edits.append((name.end, suffix))
        following = suffix
    return tuple(edits)


def _schemas(src):
    # One template row can expand in files with different lexical selections.
    uses = {}
    for start, (selected, fields) in src.trace("column_schemas"):
        line = src.position(start)[0]
        literal = line in src.code_blocks and all(":" not in ty for _, ty in fields)
        uses.setdefault(line, []).append((selected, literal, fields))
    uses = {line: group for line, group in uses.items() if any(s or lit for s, lit, _ in group)}
    if not uses:
        return
    starts = {}
    for i, t in enumerate(src.tokens):
        if t.text == "columns":
            starts.setdefault(t.line, []).append(i + 1)
    for line, group in uses.items():
        choices = set()
        for _, literal, fields in group:
            found = {_schema_edits(src.tokens, i, fields, literal) for i in starts.get(line, ())}
            choices.update(found - {None} or {None})
        if len(choices) != 1 or None in choices:
            src.review(src.offset(line), "Specify column types for each expansion of this schema")
            continue
        for end, suffix in choices.pop():
            start = end
            if suffix.startswith("\n"):
                while src.text[start - 1] in " \t":
                    start -= 1
            src.replace(start, end, suffix)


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
    _bind(src, choices)
    src.bindings["used"] = sorted(used)
