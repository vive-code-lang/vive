"""Give draft declaration switches an explicit lexical extent."""
from itertools import groupby
from operator import attrgetter
from textwrap import indent


def _scope(src, render, rows, end):
    margin = rows[0][0].column
    pad = " " * (margin - 1)
    heads = [i for i, row in enumerate(rows) if row[0].column == margin and row[0].text != "]"]
    name = ""
    mode = baseline = "checked"
    started = False
    group = None
    output = []
    pending = ""

    def put(text, target=None):
        nonlocal group, pending
        if group != target and pending.startswith("\n"):
            output.append("\n")
            pending = pending.lstrip("\n")
        if target and target != group:
            prefix, policy = target
            output.append(pad + "namespace" + (" " + prefix if prefix else "") + "\n")
            if policy != baseline:
                output.append(pad + "  arithmetic " + policy + "\n")
        group = target
        lines = text.splitlines(keepends=True)
        # Keep comments introducing the next declaration with that declaration.
        i = len(lines)
        while i and (not lines[i - 1].strip() or lines[i - 1].startswith((pad + "#", pad + "//"))):
            i -= 1
        text = pending + "".join(lines[:i])
        pending = "".join(lines[i:])
        output.append(indent(text, "  ") if target else text)

    for i, j in zip(heads, [*heads[1:], len(rows)]):
        row = rows[i]
        first = row[0]
        start = src.offset(first.line)
        stop = src.offset(rows[j][0].line) if j < len(rows) else end
        sub = rows[i + 1:j]
        nested = any(r[0].text == "namespace" for r in sub)
        if nested:
            text = render(start, src.offset(sub[0][0].line)) + _scope(src, render, sub, stop)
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
        if first.text in ("arithmetic", "defaults"):
            # The policy rule separates defaults into one declaration and
            # one arithmetic row, including the mode captured by a family.
            lines = text.splitlines(keepends=True)
            at = next((k for k, s in enumerate(lines) if s.lstrip().startswith("arithmetic ")), None)
            if at is not None:
                if at:
                    initial = "".join(lines[:at])
                    target = (name, mode) if name and initial.lstrip().startswith("instantiate ") else None
                    put(initial, target)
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
        prefix = "" if nested else name
        target = (prefix, mode) if applies and (prefix or mode != baseline) else None
        put(text, target)
    return "".join(output) + pending


def rewrite(src):
    rows = [list(items) for _, items in groupby(src.tokens, attrgetter("line"))]
    if not any(row[0].text == "namespace" for row in rows) and sum(
            row[0].text in ("arithmetic", "defaults") for row in rows) < 2:
        return
    start = src.offset(rows[0][0].line)
    end = len(src.text)
    src.replace(0, end, lambda render: render(0, start) + _scope(src, render, rows, end), order=-1)
