"""Make draft captures and transfers explicit in declaration order."""
from bisect import bisect_left
from collections import defaultdict

from .substitutions import unpacked
from .edits import fresh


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


def _after_override(tokens, i, name):
    if tokens[i].text == ",":
        i += 1
    start = i
    while tokens[i].text != ":" and tokens[i].line == tokens[start].line:
        i += 1
    if "".join(t.text.strip("`") for t in tokens[start:i]) != name:
        raise ValueError(f"locate the override for {name}")
    i += 1
    depth = 0
    while i < len(tokens):
        t = tokens[i]
        if not depth and t.text in (",", ")"):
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


def _plan(tokens, index, projected, offset, kind, roles):
    if kind != "mixed" and not any(value for _, value in roles):
        return ()
    i = index[offset]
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
            i = _after_override(tokens, i, name)
        elif value:
            pos = tokens[i - 1].end
            text = f", {name}: {value}" if parens else f" {name}:{value}"
            edits.append((pos, pos, text))
    return tuple(edits)


def _modes(src, index):
    actions = set(map(tuple, src.trace("modes")))
    for offset, change in sorted(actions):
        if change == "keep":
            continue
        if (offset, "keep") in actions or offset not in index:
            src.review(offset, "disambiguate the generated mode and place")
            continue
        i = index[offset]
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


def _scalar_places(src, index):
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
        first = index[offset]
        if operand is None:
            stop = first + 1
            src.replace(offset, offset, "edit ")
        else:
            # An identity conversion or full-width bit read can return its input.
            # The observer supplies an end only if evaluation emitted no code.
            name, end = operand
            stop = bisect_left(src.tokens, end, key=lambda t: t.start)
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


def _shadowed(src, sites, index, projected):
    """Give a static column its own name when a draft range read the outer slot."""
    uses = defaultdict(set)
    for at, (header, (keys, term)) in src.trace("range_columns"):
        for key in keys:
            uses[tuple(header), key.strip("{}")].add((at, term))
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
            i, _ = _frame_gap(src.tokens, index[at], projected)
            needed[src.tokens[i].start].update(names)
        except (KeyError, ValueError):
            src.review(at, "spell out the forwarded places in this static row")
    used = {t.text for t in src.tokens}
    selected = {span[0] for span, _, _ in src.inner_cells}
    for ((line, col), key), positions in uses.items():
        if not any(key in needed.get(at, ()) for at, term in positions if term == ".."):
            continue
        # A binding starts after static, an iteration after for or expand.
        header = [t for t in src.tokens if t.line == line and t.column > col]
        end = next((i for i, t in enumerate(header) if t.text in ("in", ":=")), len(header))
        binder = next((t for t in reversed(header[:end]) if t.text == key), None)
        if not binder:
            src.review(min(positions)[0], f"rename the column that shadows the forwarded {key} input")
            continue
        name = fresh(used, key + "_row")
        src.renamed_columns[(src.path, line, col), key] = name
        src.replace(binder.start, binder.end, name)
        for at, term in sorted(positions):
            if term == ".." or at in selected:
                continue
            if term == key and src.text.startswith("{" + key + "}", at):
                at += 1
            if not src.text.startswith(term, at):
                src.review(at, f"use {name} for the selected {key} column")
            elif term == key:
                src.replace(at, at + len(key), name)
            else:
                needle = "{" + key + "}"
                for i in range(len(term)):
                    if term.startswith(needle, i):
                        src.replace(at + i + 1, at + i + 1 + len(key), name)


def rewrite(src):
    sites = defaultdict(set)
    projected = set()
    for offset, (kind, roles) in src.trace("forwarding"):
        roles = tuple((name, src.saved_fields.get((offset, name), value)) for name, value in roles)
        sites[offset].add((kind, roles))
        if kind in ("mixed", "fields"):
            projected.add(offset)
    index = {t.start: i for i, t in enumerate(src.tokens)}
    _shadowed(src, sites, index, projected)
    _modes(src, index)
    _scalar_places(src, index)
    for offset, choices, root in unpacked(src):
        if root is None:
            sites[offset].update(("unpack", roles) for roles in choices)
        else:
            _, column = src.position(offset)
            src.replace(offset, offset, f"let ..{root}\n" + " " * (column - 1))
    for offset, alternatives in sites.items():
        try:
            plans = {_plan(src.tokens, index, projected, offset, kind, roles) for kind, roles in alternatives}
            if len(plans) != 1:
                raise ValueError("forwarded operands differ across expansions")
            for edit in plans.pop():
                src.replace(*edit)
        except (KeyError, IndexError):
            src.review(offset, "spell out the generated argument range")
        except ValueError as exc:
            src.review(offset, str(exc))
