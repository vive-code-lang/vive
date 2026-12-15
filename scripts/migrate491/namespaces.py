"""Give draft declaration switches an explicit lexical extent."""

from .columns import dimension
from .edits import indent, source_lines
from .names import quote_place
from .templates import NAME, expand_name


def _switches(rows):
    policies = sum(r[0].text in ("arithmetic", "defaults") for r in rows)
    types = sum(r[0].text == "defaults" or [t.text for t in r[:2]] == ["places", ":"] for r in rows)
    return policies > 1 or types > 1


def _issued(src):
    """Find place declarations supplied by an instance or a static row."""
    file = str(src.path)
    defaults = {}
    for i, (owner, line, _, _, bindings) in enumerate(src.origins.get(file, ()), 1):
        provider = src.files.get(src.path_for(owner)) if owner else src
        if not provider:
            continue
        row = provider.rows.get(line)
        if not row or not (row[0].text == "places" or
                           row[0].text == "signature" and len(row) > 2 and row[2].text == ":"):
            continue
        # A local assignment can also start with a place named places.
        # Only column one of the expanded source declares a default.
        if row[0].column != src.authored(file, i, 1, dedented=False)[2]:
            continue
        if calls := src.invocations.get((file, i)):
            (caller, at), _ = calls[-1]
            if src.locate(caller) != file or src.rows[at][0].text != "instantiate":
                continue
        elif provider is src and row[0].column > 1:
            at = line
        else:
            continue
        defaults.setdefault(at, []).append((i, provider, row, bindings))
    return defaults


def _declaration(provider, row, bindings):
    i = provider.index_at(row[0].start)
    aliases = {alias: key for form in provider.column_inputs
               if form["first"] <= i < form["stop"]
               for alias, key in form.get("issued_keys", {}).items() if key in bindings}
    bindings = bindings | {alias: bindings[key] for alias, key in aliases.items()}
    counts = {key for token in row if token.start in provider.dimension_sites
              and (term := NAME.match(provider.text, token.start))
              and (key := expand_name(term[0], bindings)[0])}

    def substitute(token):
        raw = token[0]
        key, selected = expand_name(raw, bindings)
        if aliases.get(key, key) in counts:
            return dimension(selected)
        return raw if selected == raw.replace("`", "") else quote_place(selected)
    return NAME.sub(substitute, provider.apply((row[0].start, row[-1].end)))


def _scope(src, render, rows, end, defaults):
    margin = rows[0][0].column
    pad = " " * (margin - 1)
    heads = [i for i, row in enumerate(rows) if row[0].column == margin and row[0].text != "]"]
    name = ""
    mode = baseline = "checked"
    place_type = root_type = None
    started = False
    group = None
    output = []
    pending = ""

    def group_for(prefix):
        if prefix or mode != baseline or place_type != root_type:
            return prefix, mode, place_type

    def put(text, target=None):
        nonlocal group, pending
        if group != target and pending.startswith("\n"):
            output.append("\n")
            pending = pending.lstrip("\n")
        if target and target != group:
            prefix, policy, default = target
            output.append(pad + "namespace" + (" " + prefix if prefix else "") + "\n")
            if default != root_type:
                output.append(pad + "  " + default + "\n")
            if policy != baseline:
                output.append(pad + "  arithmetic " + policy + "\n")
        group = target
        lines = source_lines(text)
        # Keep comments introducing the next declaration with that declaration.
        i = len(lines)
        while i and (not lines[i - 1].strip() or lines[i - 1].startswith((pad + "#", pad + "//"))):
            i -= 1
        text = pending + "".join(lines[:i])
        pending = "".join(lines[i:])
        output.append(indent(text, "  ") if target else text)

    def places(text):
        nonlocal place_type, root_type, pending
        first, newline, rest = text.partition("\n")
        value, mark, note = first.partition("#")
        clause, ty = value.split(":", 1)
        place_type = f"{clause.strip()}: {ty.strip()}"
        if root_type is None:
            root_type = place_type
            put(text)
        else:
            if mark:
                pending += pad + mark + note + newline
            pending += rest

    for i, j in zip(heads, [*heads[1:], len(rows)]):
        row = rows[i]
        first = row[0]
        start = src.offset(first.line)
        stop = src.offset(rows[j][0].line) if j < len(rows) else end
        sub = rows[i + 1:j]
        nested = any(r[0].text == "namespace" for r in sub)
        if nested or _switches(sub):
            text = render(start, src.offset(sub[0][0].line)) + _scope(src, render, sub, stop, defaults)
        else:
            text = render(start, stop)
        if first.text == "namespace" and (len(row) == 1 or row[1].text != "types"):
            line, _, remainder = text.partition("\n")
            words = line.split(None, 2)
            name = words[1] if len(row) > 1 else ""
            note = words[2:] if name else words[1:]
            if note:
                pending += pad + " ".join(note) + "\n"
            pending += remainder
            continue
        if [t.text for t in row[:2]] == ["places", ":"]:
            places(text)
            continue
        if first.text in ("arithmetic", "defaults"):
            # The policy rule separates defaults into one declaration and
            # one arithmetic row, including the mode captured by a family.
            lines = source_lines(text)
            at = next((k for k, s in enumerate(lines) if s.lstrip().startswith("arithmetic ")), None)
            if at is not None:
                for initial in lines[:at]:
                    if initial.lstrip().startswith("places:"):
                        places(initial)
                    else:
                        put(initial, group_for(name) if initial.lstrip().startswith("instantiate ") else None)
                policy, mark, note = lines[at].partition("#")
                mode = " ".join(policy.split()[1:])
                if not started and not name:
                    baseline = mode
                    put("".join(lines[at:]))
                    started = True
                else:
                    if mark:
                        pending += pad + mark + note
                    pending += "".join(lines[at + 1:])
                continue
        words = text.split(None, 3)
        if words and words[0] in ("pub", "private"):
            words = words[1:]
        if words and words[0] == "policy":
            words = words[1:]
        kind = words[0] if words else ""
        applies = kind in ("fn", "extern", "instantiate") or words[:2] == ["static", "for"]
        if kind == "proc" and all(t.text != "proc" for t in row[:3]):
            applies = True
        if first.text == "private" and text.lstrip().startswith("private "):
            applies = kind not in {"ambient", "asm", "foreign", "mobile", "proc", "record",
                                   "resource", "table", "type", "variant"}
        if applies or kind in ("family", "fragment"):
            started = True
        if kind == "family" and mode != baseline:
            src.review(start, "Keep the arithmetic policy at this family definition")
        put(text, group_for("" if nested else name) if applies else None)
        if defaults:
            # Apply repeated static instances in expansion order.
            active = rows[i:j] if kind == "static" else [row]
            fields = (d for r in active for d in defaults.get(r[0].line, ()))
            for _, provider, slots, bindings in sorted(fields):
                text = pad + _declaration(provider, slots, bindings) + "\n"
                (places if slots[1].text == ":" else put)(text)
    return "".join(output) + pending


def rewrite(src):
    rows = list(src.rows.values())
    defaults = _issued(src)
    if not defaults and not any(row[0].text == "namespace" for row in rows) and not _switches(rows):
        return
    # Generated method selections are inserted after the leading imports.
    # Leave that boundary outside the declaration-policy scope.
    imports = {item["line"] for item in src.imports}
    first = next(i for i, row in enumerate(rows) if row[0].line not in imports)
    rows = rows[first:]
    start = src.offset(rows[0][0].line)
    end = len(src.text)
    src.replace(start, end, lambda render: _scope(src, render, rows, end, defaults), order=-1)
