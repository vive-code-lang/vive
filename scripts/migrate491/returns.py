"""Make the transfers selected by draft lowering explicit."""
from collections import defaultdict
from itertools import groupby


def _offset(src, site):
    file, (line, column) = site
    owner, line, column = src.authored(file, line, column)
    if owner == src.path:
        return src.offset(line, column)


def _assignment(src, head, arms):
    eq, first, _, _ = arms[0]
    expanded = first.line > head.line and any(
        t.text == "static" for t in src.tokens if eq.end < t.start < arms[-1][-1].end)

    def write(render):
        destination = render(head.start, eq.end)
        # Static rows can instantiate the same predicate several times.
        # A one-pass block lets the first selected store skip later expansions.
        result = ["repeat"] if expanded else []
        prev = eq.end
        for i, (_, test, arrow, last) in enumerate(arms):
            gap = render(prev, test.start)
            branch = test.text != "_"
            child = "\n" + " " * (test.column + 1) if expanded and branch else " then "
            if expanded:
                result.append(gap)
            elif i or gap.strip():
                result.append(gap.rstrip(" \t") + " " * (head.column - 1))
                if i:
                    result.append("else ")
            if branch:
                result.append("if " + render(test.start, arrow.start).rstrip() + child)
            result.append(destination + " " + render(arrow.end, last.end).lstrip())
            if expanded and branch:
                result.append(child + "break")
            prev = last.end
        if expanded:
            indent = " " * (head.column - 1)
            result.append("\n" + indent + "  break\n" + indent + "until true")
        return "".join(result)

    src.replace(head.start, arms[-1][-1].end, write)


def _tuple_body(src, row, token):
    # An inline header used to accept comma-separated results on
    # either side of 'else', including a shorter list with defaults.
    i = row.index(token)
    if not i or row[i - 1].text not in ("=>", "="):
        return
    depth, nested = 0, 0
    markers = {}
    for t in row[i + 1:]:
        if t.text in ("(", "["):
            depth += 1
        elif t.text in (")", "]"):
            depth -= 1
        elif not depth:
            if t.text == "if":
                nested += 1
            elif nested and t.text == "else":
                nested -= 1
            elif not nested:
                markers[t.text] = t
    if not {"then", "else", ","} <= markers.keys():
        return
    then, other = markers["then"], markers["else"]
    indent = "\n" + " " * (row[0].column + 1)
    start = row[i - 2].end

    def write(render):
        render(start, token.start)  # Replaces the header's migrated marker.
        condition = render(token.start, then.start)
        yes = render(then.end, other.start).strip()
        no = render(other.end, row[-1].end).strip()
        return indent + condition + "return " + yes + indent + "return " + no

    src.replace(start, row[-1].end, write)


def _exits(src, rows, tokens):
    predicates = {offset: _offset(src, start) for offset, start in src.trace("predicates")}
    actions = defaultdict(set)
    bodies = set()
    for offset, (op, declaration) in src.trace("returns"):
        parent = _offset(src, declaration)
        owner = rows.get(src.position(parent)[0], []) if parent is not None else []
        if op == "inline":
            bodies.add(offset)
            continue
        token = tokens.get(offset)
        if token is None:
            src.review(offset, "locate the draft return in the expanded source")
            continue
        if owner and owner[0].text == "edit" and "as" in [t.text for t in owner]:
            forwarded = any(a.text == "->" and b.text == ".." for a, b in zip(owner, owner[1:]))
            if op == "fail":
                op = "yield fail"
            elif not forwarded:
                op = "yield"
        actions[offset].add(op)

    for offset in bodies:
        token = tokens.get(offset)
        if token and token.text == "if":
            _tuple_body(src, rows[token.line], token)

    for offset, choices in actions.items():
        if len(choices) != 1:
            src.review(offset, "this transfer targets different scopes in different expansions")
            continue
        op = choices.pop()
        token = tokens[offset]
        if offset in predicates:
            test = predicates[offset]
            if test is None:
                src.review(offset, "the predicate and return belong to different source files")
                continue
            src.replace(test, test, "if ", order=-5)
            before = "" if src.text[offset - 1].isspace() else " "
            after = "" if src.text[token.end].isspace() else " "
            src.replace(offset, token.end, before + op + after)
        elif token.text == op:
            continue
        elif token.text == "return" or (token.text == "fail" and op == "yield fail"):
            src.replace(offset, token.end, op)
        else:
            # Grouped byte literals and conditional arms stamp the generated
            # return at the key. Other implicit exits use the first operand.
            row = rows[token.line]
            after = next((b for a, b in zip(row, row[1:]) if a.text == "=>" and offset < a.start), token)
            src.replace(after.start, after.start, op + " ", order=-5)


def rewrite(src):
    tokens = {t.start: t for t in src.tokens}
    rows = {n: list(group) for n, group in groupby(src.tokens, key=lambda t: t.line)}
    _exits(src, rows, tokens)
    groups = defaultdict(set)
    for offset, sites in src.trace("choices"):
        groups[offset].add(tuple(_offset(src, site) for site in sites))
    for offset, arms in groups.items():
        if offset not in tokens or any(p not in tokens for arm in arms for p in arm):
            src.review(offset, "locate this ordered assignment in the expanded source")
            continue
        _assignment(src, tokens[offset], [tuple(tokens[p] for p in arm) for arm in sorted(arms)])
