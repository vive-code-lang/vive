"""Make draft captures and transfers explicit in declaration order."""
from collections import defaultdict

from .substitutions import rename_inputs, unpacked
from .edits import all_spellings, fresh
from .templates import NAME, expand_name


def _frame_gap(tokens, start, projected):
    # Physical operands omit their sites. Skip windows and nested calls.
    stack = []
    for i in range(start, len(tokens)):
        text = tokens[i].text
        if not stack and tokens[i].line != tokens[start].line:
            break
        if text in ("(", "["):
            stack.append(text)
        elif text in (")", "]"):
            stack.pop()
        elif text == ".." and stack in ([], ["("]) and tokens[i].start not in projected:
            return i, bool(stack)
    raise ValueError("locate the forwarded frame inputs")


def _after_override(src, i, name):
    tokens = src.tokens
    if tokens[i].text == ",":
        i += 1
    start = i
    # The binder checked the label and the order. Its authored name can
    # come from a static row or a fragment input.
    while tokens[i].text not in (":", ",", ")") and tokens[i].line == tokens[start].line:
        i += 1
    if tokens[i].text != ":":
        raise ValueError(f"locate the override for {name}")
    i += 1
    depth = 0
    while i < len(tokens):
        t = tokens[i]
        if not depth and (t.text in (",", ")") or t.start in src.separators):
            break
        # A spaced group can contain another simple operand after this one.
        if not depth and i > start and t.start > tokens[i - 1].end:
            prev = tokens[i - 1].text
            if prev not in ("edit", "move", "if", "in", "then", "else") and t.text not in ("in", "then", "else"):
                if (prev[-1].isalnum() or prev in (")", "]", "?")) and t.text[0].isalnum():
                    break
        if t.text in ("(", "[", "{"):
            depth += 1
        elif t.text in (")", "]", "}"):
            depth -= 1
        i += 1
    return i


def _plan(src, projected, offset, kind, roles):
    tokens = src.tokens
    if kind != "mixed" and not any(value for _, value in roles):
        return ()
    i = src.token_index[offset]
    parens = True
    if kind == "unpack":
        i, parens = _frame_gap(tokens, i, projected)
        names = (", " if parens else " ").join(value for _, value in roles)
        return ((tokens[i].start, tokens[i].end, names),)
    if kind == "frame":
        i, parens = _frame_gap(tokens, i, projected)
    if tokens[i].text != "..":
        raise ValueError("locate the authored argument range")
    i += 1
    if kind in ("mixed", "fields"):
        i += 1
        while tokens[i].text == ".":
            i += 2
    if kind == "scope" and all(value and value.startswith("move ") for _, value in roles):
        places = " ".join(value.removeprefix("move ") for _, value in roles)
        return ((offset, tokens[i - 1].end, "move " + places),)
    edits = []
    if kind == "mixed":
        if tokens[i].text != "..":
            raise ValueError("locate the lexical fallback after the source")
        edits.append((tokens[i - 1].end, tokens[i].end, ""))
        i += 1

    # Null keeps the inferred role. An empty string marks a written override.
    last = max((j for j, (_, value) in enumerate(roles) if value), default=-1)
    for name, value in roles[:last + 1]:
        if value == "":
            i = _after_override(src, i, name)
        elif value:
            pos = tokens[i - 1].end
            text = f", {name}: {value}" if parens else f" {name}:{value}"
            edits.append((pos, pos, text))
    return tuple(edits)


def _modes(src):
    actions = set(map(tuple, src.trace("modes")))
    for offset, change in sorted(actions):
        if change == "keep":
            continue
        if (offset, "keep") in actions or offset not in src.token_index:
            src.review(offset, "disambiguate the generated mode and place")
            continue
        i = src.token_index[offset]
        t = src.tokens[i]
        if change == "move" and t.text == "take":
            src.replace(offset, t.end, "move")
        elif change == "comma" and t.text in ("edit", "move"):
            # In a shorthand call the comma joins two positional spellings.
            stop = src.tokens[i + 1].start
            if src.text[t.end:stop].isspace():
                src.replace(t.end, stop, ",")
            else:
                src.review(offset, "separate the positional operands with a comma")
        else:
            src.review(offset, "spell out the generated operand mode")


def _scalar_places(src):
    """Preserve the mutable scalar slots supplied by draft result calls."""
    choices = defaultdict(set)
    for offset, ((file, _), (place, (direct, end))) in src.trace("scalar_place"):
        if place and not direct and end:
            owner, line, col = src.authored(file, *end)
            end = src.offset(line, col) if owner == src.path else None
        operand = (place, end or offset) if place and not direct else None
        choices[offset].add((place is not None, operand))
    for offset, variants in choices.items():
        if len(variants) != 1:
            src.review(offset, "separate physical inputs copied in some expansions and edited in others")
            continue
        (edit, operand), = variants
        if not edit:
            continue
        first = src.token_index[offset]
        if operand is None:
            stop = first + 1
            src.replace(offset, offset, "edit ")
        else:
            # An identity conversion or full-width bit read can return its input.
            # The observer supplies an end only if evaluation emitted no code.
            name, end = operand
            stop = src.index_at(end)
            values = [t for t in src.tokens[first:stop] if t.text.strip("`") == name]
            if len(values) != 1:
                src.review(offset, "pass the scalar place explicitly with edit")
                continue
            selected, = values
            src.replace(offset, end, lambda render, t=selected: "edit " + render(t.start, t.end))
        # A new marker also applies to later names in a spaced group.
        for i in (first, stop):
            if i < len(src.tokens) and src.tokens[i].start in src.separators:
                end = src.tokens[i - 1].end
                src.replace(end, end, ",")


def implicit_columns(files):
    """Reserve separate row and input names when an implicit call needs the original slot."""
    rows = set()
    for src in files.values():
        implicit = {(at, name) for at, (kind, roles) in src.trace("forwarding") if kind == "scope"
                    for name, value in roles if value is None}
        rows.update((head, key) for at, (head, (keys, term)) in src.trace("range_columns")
                    if term == ".." for key in keys if (at, key) in implicit)
    # Several headers can supply one worker, even across imported files.
    used = all_spellings(files.values()) if rows else set()
    names = {key: fresh(used, key + "_row") for key in sorted({key for _, key in rows})}
    inputs = {key: fresh(used, "selected_" + key) for key in names}
    return {(head, key): names[key] for head, key in rows}, inputs


def _supplied_columns(src, head, key, header):
    """An ordinal and a value can exchange their labels across calls."""
    path, line, _ = head
    calls = src.template_calls.get((path, src.template_lines.get(line)), ())
    if not calls or not (scope := src.static_scopes.get(f"{path}:{line}")):
        return
    labels = {field: {expand_name(field, dict(args))[1].strip("{}") for _, args in calls}
              for field in scope[2]}
    if not any(key in names for names in labels.values()):
        return
    for token in header:
        raw = NAME.match(src.text, token.start)
        if raw and (names := labels.get(raw[0])):
            field = raw[0].strip("{}")
            if key in names or (head in src.numeric_rows and names != {field}):
                yield raw.span(), field, names | {field}


def _project_formals(src, uses, selected):
    """A helper's explicit operand can follow a column in only some calls."""
    formals = {(line, key) for line, (key, _) in src.trace("template_formal")}
    columns = defaultdict(dict)
    for (head, key), positions in uses.items():
        for pos, term in positions:
            if term == key and pos not in selected and (name := src.column_reads.get((pos, key))):
                columns[pos][head, key] = name
    for pos, choices in columns.items():
        wrapped = src.text[pos] == "{"
        t = src.token_at(pos + int(wrapped))
        if not t:
            continue
        header = src.template_lines.get(t.line)
        hole = "{" + t.text + "}"
        if (header, t.text) not in formals and (header, hole) not in formals:
            continue
        formal = hole if wrapped and (header, hole) in formals else t.text
        fallback = src.renamed_formals.get(header, {}).get(formal, formal).strip("{}")
        for site, bindings in src.expanded_bindings[t.line].items():
            reads = src.range_reads.get((pos, *site), ())
            active = {name for role, name in choices.items() if role in reads}
            # Unchanged spellings can be absent from the trace. Match an
            # actual to the supplied binder in its nearest enclosing row.
            calls = src.invocations.get(site, ())
            for depth, ((file, line), _) in enumerate(calls):
                if active:
                    break
                path = src.path_for(file)
                outer = dict(calls[depth+1][1]) if depth+1 < len(calls) else {}
                for ((origin, row, _), key), name in choices.items():
                    if path == origin and outer.get(key, key) == bindings.get(formal):
                        scope = src.files[path].static_scopes.get(f"{path}:{row}")
                        if scope and scope[0].line < line <= scope[1].line:
                            active.add(name)
            if len(active) > 1:
                src.review(pos, "choose which selected column supplies this argument")
                continue
            name = active.pop() if active else fallback
            grants = src.worker_roles.grants[t.line].setdefault(site, {})
            grants[t.start, t.text] = name if wrapped else "{" + name + "}"
        selected.add(pos)


def _shadowed(src, sites, projected):
    """Give a static column its own name when a draft range read the outer slot."""
    uses = defaultdict(set)
    for at, (header, (keys, term)) in src.trace("range_columns"):
        for key in keys:
            uses[header, key.strip("{}")].add((at, term))
    for head, key in src.forwarded_columns:
        if head[0] == src.path:
            uses.setdefault((head, key), set())
    if not uses:
        return
    needed = defaultdict(set)
    frames = defaultdict(set)
    for at, names in src.trace("fragment_roles"):
        frames[at].update(names)
    for at, rows in sites.items():
        for kind, roles in rows:
            inputs = frames if kind == "frame" else needed
            for name, arg in roles:
                if (kind in ("scope", "frame") and arg != "") or (kind == "mixed" and arg):
                    inputs[at].add((arg or name).split()[-1].lstrip("&").partition(".")[0])
    for at, names in frames.items():
        try:
            i, _ = _frame_gap(src.tokens, src.token_index[at], projected)
            needed[src.tokens[i].start].update(names)
        except (KeyError, ValueError):
            src.review(at, "spell out the forwarded places in this static row")
    used = src.spellings | set(src.forwarded_columns.values())
    selected = {span[0] for span, _, _ in src.inner_cells}
    if src.column_reads:
        _project_formals(src, uses, selected)
    for (head, key), positions in uses.items():
        path, line, col = head
        name = src.forwarded_columns.get((head, key))
        if not name and (path != src.path or not any(
                key in needed.get(at, ()) for at, term in positions if term == "..")):
            continue
        if path == src.path:
            # A binding starts after static, an iteration after for or expand.
            header = [t for t in src.rows[line] if t.column > col]
            end = next((i for i, t in enumerate(header) if t.text in ("in", ":=")), len(header))
            binder = next((t for t in reversed(header[:end]) if t.text == key), None)
            if not binder and (head, key) in src.renamed_columns:
                continue
            name = name or fresh(used, key + "_row")
            if not binder:
                matches = list(_supplied_columns(src, head, key, header[:end]))
                if not matches or any(at not in selected for _, _, labels in matches
                                      for k in labels for at, term in uses.get((head, k), ()) if term != ".."):
                    src.review(src.offset(line, col), f"rename the column that shadows the forwarded {key} input")
                    continue
                for span, field, labels in matches:
                    if (head, field) in src.renamed_columns:
                        continue
                    if len(matches) > 1:
                        # Only the lexical binder uniquely identifies this column.
                        labels = {field}
                        name = fresh(used, (field if field.isidentifier() else key) + "_row")
                    src.input_patterns.add(span[0])
                    src.renamed_columns.update({(head, k): name for k in labels})
                    yield span[0], span[1], name
                continue
            yield binder.start, binder.end, name
        src.renamed_columns[head, key] = name
        column = name
        for at, term in sorted(positions):
            if term == ".." or at in selected:
                continue
            name = src.column_reads.get((at, key), column)
            if term == key and src.text.startswith("{" + key + "}", at):
                at += 1
            if not src.text.startswith(term, at):
                src.review(at, f"use {name} for the selected {key} column")
            elif term == key:
                yield at, at + len(key), name
            else:
                needle = "{" + key + "}"
                for i in range(len(term)):
                    if term.startswith(needle, i):
                        yield at + i + 1, at + i + 1 + len(key), name


def rewrite(src):
    sites = defaultdict(set)
    projected = set()
    for offset, (kind, roles) in src.trace("forwarding"):
        roles = tuple((name, src.saved_fields.get((offset, name), value)) for name, value in roles)
        sites[offset].add((kind, roles))
        if kind in ("mixed", "fields"):
            projected.add(offset)
    rename_inputs(src, _shadowed(src, sites, projected))
    _modes(src)
    _scalar_places(src)
    for offset, choices, root in unpacked(src):
        if root is None:
            sites[offset].update(("unpack", roles) for roles in choices)
        else:
            _, column = src.position(offset)
            src.replace(offset, offset, f"let ..{root}\n" + " " * (column - 1))
    for offset, alternatives in sites.items():
        try:
            plans = {_plan(src, projected, offset, kind, roles) for kind, roles in alternatives}
            if len(plans) != 1:
                raise ValueError("forwarded operands differ across expansions")
            for edit in plans.pop():
                src.replace(*edit)
        except (KeyError, IndexError):
            src.review(offset, "spell out the generated argument range")
        except ValueError as exc:
            src.review(offset, str(exc))
