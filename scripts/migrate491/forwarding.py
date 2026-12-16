"""Make draft captures and transfers explicit in declaration order."""
from collections import defaultdict

from .substitutions import rename_inputs, unpacked
from .edits import all_spellings, fresh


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


def _plan(src, projected, offset, kind, roles, variants):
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
    if kind == "scope" and all(value and value.startswith("move ") and (offset, name) not in variants
                               for name, value in roles):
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
            stem = f", {name}: " if parens else f" {name}:"
            role = offset, name
            if role in variants:
                def text(_, role=role, stem=stem, value=value):
                    return stem + variants[role].get(role, value)
            else:
                text = stem + value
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


def _place(arg):
    place = arg.split()[-1].lstrip("&")
    root = place.partition(".")[0]
    return arg.removesuffix(place), root, place[len(root):]


def _calls(src, planning=False):
    """A positional frame needs an explicit override only when its input changed."""
    yield from src.trace("forwarding")
    for at, names in src.trace("fragment_roles"):
        if planning or any((at, name) in src.protected_inputs for name in names):
            yield at, ("frame", [(name, None) for name in names])


def implicit_columns(files):
    """Find the exact operand each active range forwards across a column binding."""
    rows = defaultdict(set)
    for src in files.values():
        gaps = defaultdict(set)
        for at, (head, (keys, term)) in src.trace("range_columns"):
            if term == "..":
                for key in keys:
                    gaps[at, key.strip("{}")].add(head)
        if not gaps:
            continue
        projected = {pos for pos, (kind, _) in src.trace("forwarding") if kind in ("mixed", "fields")}
        for at, (kind, roles) in _calls(src, planning=True):
            gap = at
            if kind == "frame":
                try:
                    i, _ = _frame_gap(src.tokens, src.token_index[at], projected)
                except (KeyError, ValueError):
                    src.review(at, "spell out the forwarded places in this static row")
                    continue
                gap = src.tokens[i].start
            for name, arg in roles:
                if arg is None and kind in ("scope", "frame"):
                    arg = name
                if not arg or kind == "fields":
                    continue
                _, root, _ = _place(arg)
                for head in gaps.get((gap, root), ()):
                    rows[head, root].add((src, at, name))
    # Several headers can supply one worker, even across imported files.
    used = all_spellings(files.values()) if rows else set()
    names = {key: fresh(used, key + "_row") for key in sorted({key for _, key in rows})}
    inputs = {key: fresh(used, "selected_" + key) for key in names}
    return {(head, key): names[key] for head, key in rows}, inputs, rows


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


def _shadowed(src):
    """Give a static column its own name when a draft range read the outer slot."""
    if not src.forwarded_columns:
        return
    uses = {role: set() for role in src.forwarded_columns if role[0][0] == src.path}
    for at, (head, (keys, term)) in src.trace("range_columns"):
        for key in keys:
            role = head, key.strip("{}")
            if role in src.forwarded_columns:
                uses.setdefault(role, set()).add((at, term))
    selected = {span[0] for span, _, _ in src.inner_cells}
    if src.column_reads:
        _project_formals(src, uses, selected)
    for (head, key), positions in uses.items():
        path, line, col = head
        name = src.forwarded_columns[head, key]
        if path == src.path:
            # A binding starts after static, an iteration after for or expand.
            header = [t for t in src.rows[line] if t.column > col]
            end = next((i for i, t in enumerate(header) if t.text in ("in", ":=")), len(header))
            binder = next((t for t in reversed(header[:end]) if t.text == key), None)
            if not binder:
                src.review(src.offset(line, col), f"rename the column that shadows the forwarded {key} input")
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


def _operand(src, role, value):
    if value == "":
        return value
    if role in src.saved_fields:
        return src.saved_fields[role]
    if names := src.protected_inputs.get(role):
        prefix, root, suffix = _place(value or role[1])
        return prefix + names.get(root, root) + suffix
    return value


def _protected_inputs(src):
    """An override must carry the mode the omitted input got from its callee."""
    from .numbers import observed_instance, worker_variants

    roles = defaultdict(list)
    for at, (site, (rows, (name, arg))) in src.trace("implicit_input"):
        role = at, name
        if role in src.protected_inputs and role not in src.saved_fields:
            roles[role].append((site, rows, _operand(src, role, arg)))
    variants = {}
    staged = defaultdict(lambda: defaultdict(dict))
    for role, calls in roles.items():
        values = {arg for _, _, arg in calls}
        src.saved_fields[role] = min(values)
        if len(values) == 1:
            continue
        line = src.position(role[0])[0]
        for site, rows, arg in calls:
            _, use = observed_instance(src, *site, rows=rows)
            staged[line, site][use][role] = arg
    lines = defaultdict(list)
    for (line, site), slots in staged.items():
        first = next(iter(slots.values()))
        if all(shape == first for shape in slots.values()):
            # The enclosing call determines the mode. Keep the written loop.
            lines[line].append((observed_instance(src, *site)[1], first))
        else:
            lines[line].extend(slots.items())
    for line, calls in lines.items():
        forms, active = worker_variants(src, line, calls)
        for role in {key for form in forms for key in form}:
            variants[role] = active
    return variants


def rewrite(src):
    sites = defaultdict(set)
    projected = set()
    variants = _protected_inputs(src) if src.protected_inputs else {}
    for offset, (kind, roles) in _calls(src):
        roles = tuple((name, _operand(src, (offset, name), value)) for name, value in roles)
        sites[offset].add((kind, roles))
        if kind in ("mixed", "fields"):
            projected.add(offset)
    rename_inputs(src, _shadowed(src))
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
            plans = {_plan(src, projected, offset, kind, roles, variants) for kind, roles in alternatives}
            if len(plans) != 1:
                raise ValueError("forwarded operands differ across expansions")
            for edit in plans.pop():
                src.replace(*edit)
        except (KeyError, IndexError):
            src.review(offset, "spell out the generated argument range")
        except ValueError as exc:
            src.review(offset, str(exc))
