"""Preserve symbolic member selections and use-site table captures."""
from collections import defaultdict
from itertools import groupby


def _members(tokens):
    """Locate bare member and label tokens, including split :: qualifiers."""
    by_line = defaultdict(list)
    for i, t in enumerate(tokens):
        if not t.text.isidentifier():
            continue
        left = [p.text for p in tokens[max(0, i - 2):i] if p.line == t.line]
        if left and left[-1] in ("fn", "proc"):
            continue
        right = [p.text for p in tokens[i + 1:i + 3] if p.line == t.line]
        if (left[-1:] in (["."], ["::"]) or left == [":", ":"]
                or right[:1] == [":"] and right != [":", ":"]):
            by_line[t.line].append(t)
    return by_line


def _replaced(t, changes):
    """Replay the draft edits forward until one consumes this whole token."""
    offset = t.column - 1
    for start, removed, inserted in reversed(changes):
        if offset >= start + removed:
            offset += inserted - removed
        elif offset >= start:
            return offset == start and removed == len(t.text)
    return False


def _static_rows(tokens):
    rows, defaults = {}, {}
    margin = offset = 0
    for line, group in groupby(tokens, key=lambda t: t.line):
        row = list(group)
        head = [t.text for t in row[:2]]
        if "fragment" in head or "family" in head:
            margin = row[0].column
            defaults = {a.text: b for a, sep, b in zip(row, row[1:], row[2:]) if sep.text == "="}
        elif row[0].column <= margin and head[0] != "]":
            defaults = {}
        if head == ["static", "expand"]:
            rows[line] = offset, set(), defaults
        offset += len(row)
    return rows


def _late_names(src, expansions, choices):
    """Keep template operands that the draft expanded a second time in a static row."""
    ts = src.tokens
    for i, bindings, defaults in expansions.values():
        if not bindings:
            continue
        t = ts[i]
        split = next(j for j in range(i + 2, len(ts)) if ts[j].text == "in")
        names = {b.text for b in ts[i + 2:split] if b.text.isidentifier()}
        end = next((j for j in range(split, len(ts)) if ts[j].column <= t.column), len(ts))
        body = {x.text for x in ts[split:end] if x.line != t.line}
        late = set()
        for formal, value in bindings:
            if formal not in body:
                continue
            late.update(n for n in names if "{" + n + "}" in value)
            arg = defaults.get(formal)
            if value in names and arg and arg.text == value:
                choices[arg.start].add(True)
                late.add(value)
        if not late:
            continue
        for j in range(i + 2, end):
            x = ts[j]
            if x.line == t.line and j > split:
                continue
            if x.text in late and ts[j - 1].text != "{" and x.start not in choices:
                choices[x.start].add(True)


def _origins(src):
    for file, rows in src.origins.items():
        for row in rows:
            if (row[0] or file) == str(src.path):
                yield row
    # Expanding a fragment removed the invocation row. Its arguments
    # may already contain member names selected by a static loop.
    for _, _, _, row in src.trace("fragment_read"):
        yield row


def rewrite(src):
    members = _members(src.tokens)
    choices = defaultdict(set)
    captures = defaultdict(set)
    expansions = _static_rows(src.tokens)
    for _, line, changes, declared, bindings in _origins(src):
        if line in expansions:
            expansions[line][1].update(bindings.items())
        for t in members.get(line, ()):
            if t.text in bindings and not declared.get(t.text):
                choices[t.start].add(_replaced(t, changes))

    for pos, (name, decision) in src.trace("substitutions"):
        start = src.offset(*pos)
        if isinstance(decision, list):
            captures[start].add((name, tuple(map(tuple, decision))))
        else:
            choices[start].add(decision)

    _late_names(src, expansions, choices)
    for t in src.tokens:
        if t.start in src.input_patterns:
            continue  # The caller now supplies this complete input pattern.
        options = choices.get(t.start)
        if options and True in options and t.text.isidentifier():
            if False in options:
                src.review(t.start, "this member is literal in some rows and substituted in others")
            else:
                src.replace(t.start, t.end, lambda render, t=t: "{" + render(t.start, t.end) + "}")
        if t.start in captures:
            options = captures[t.start]
            name, rows = next(iter(options))
            if len(options) != 1 or name != t.text:
                src.review(t.start, "specialize this table selector with its captured bindings")
            else:
                src.static_lists.setdefault(t.start, rows)
        if t.start in src.static_lists:
            literal = "[" + ", ".join(" ".join(row) for row in src.static_lists[t.start]) + "]"
            src.replace(t.start, t.end, literal)
