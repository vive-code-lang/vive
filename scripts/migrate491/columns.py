"""Select schema owners before the migration binds file and package imports."""
from itertools import groupby


def _defaults(tokens, index, name):
    lines = groupby((tokens[i] for i in range(index, -1, -1)), key=lambda t: t.line)
    _, line = next(lines)
    indent = list(line)[-1].column
    for _, line in lines:
        row = list(line)[::-1]
        if row[0].column >= indent or row[0].text == "]":
            continue
        indent = row[0].column
        words = [t.text for t in row]
        if "fragment" in words[:2] or "family" in words[:2]:
            return [row[j+2] for j in range(len(row)-2) if words[j:j+2] == [name, "="]]
        if indent == 1:
            break
    return ()


def _bind(src, index, names):
    """Find the innermost static binding, including inline elements."""
    tokens = src.tokens
    name = tokens[index].text
    for form in reversed(src.column_inputs):
        if not (form["first"] <= index < form["stop"] and name in form["fields"]):
            continue
        field = form["fields"].index(name)
        # Other consumers can still use these same spellings as code labels.
        for row in form["rows"]:
            if target := names.get(row[field]):
                row[field] = target
                src.static_lists[tokens[form["selector"]].start] = form["rows"]
        cells = [tokens[r[field]] for r in form["cells"]]
        break
    else:
        cells = _defaults(tokens, index, name)
    for t in cells:
        if target := names.get(t.text):
            src.replace(t.start, t.end, target)


def rewrite(src):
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
        if head == group:
            continue
        selector = group if group == worker else group + "." + worker[len(group) + 1:]
        if head == worker:
            src.replace(start, tokens[0].end, selector)
        elif after == "." and head + "_" + tokens[2].text == worker:
            src.replace(start, tokens[2].end, selector)
        elif after == "{" and head.startswith(group + "_"):
            dot = start + len(group)
            src.replace(dot, dot + 1, ".")
        elif selector != worker and (after == "[" or (head == "{" and tokens[2].text == "}")):
            if head == "{":
                i += 1
            choices.setdefault(i, {})[worker] = selector
    for i, names in choices.items():
        _bind(src, i, names)
    src.bindings["used"] = sorted(used)
