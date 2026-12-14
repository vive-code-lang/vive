"""Make the transfers selected by draft lowering explicit."""
from bisect import bisect_left, bisect_right
from collections import defaultdict
from itertools import groupby
from textwrap import indent

from .edits import comments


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


def _tuple_update(src, first, head, then, other, last):
    indent = "\n" + " " * (head.column - 1)

    def write(render):
        def values(start, end):
            row = render(start, end).strip()
            return row[1:-1] if row.startswith("(") and row.endswith(")") else row

        dest = render(head.start, first.start)
        test = render(first.end, then.start).strip()
        yes, no = values(then.end, other.start), values(other.end, last.end)
        if test.removeprefix("!").lstrip().startswith("try "):
            return f"if {test}{indent}  {dest}{yes}{indent}else{indent}  {dest}{no}"
        return f"{dest}match {test}{indent}  true => {yes}{indent}  false => {no}"

    src.replace(head.start, last.end, write)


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


def _forwarded_editors(src, rows, tokens):
    editors = set()
    for row in rows.values():
        start = None
        for i, token in enumerate(row[:-1]):
            if token.text == "edit" and [t.text for t in row[i + 1:i + 3]] == ["region", "<"]:
                start = token.start
            elif token.text in ("{", ";"):
                start = None
            elif start is not None and token.text == "->" and row[i + 1].text == "..":
                editors.add(start)
                src.replace(row[i - 1].end, row[i + 1].end, "")
                start = None
    for offset, origin in src.trace("editorExits"):
        parent = _offset(src, origin)
        if parent in tokens and tokens[parent].text == "edit" and parent not in editors:
            src.review(offset, "this region returns from a resident edit. Bind its result and yield it in that edit")
    return editors


def expand_arm(src, tokens, head, pad):
    """Make room when an inline conditional arm becomes several statements."""
    if head and tokens[head - 1].text in ("then", "else"):
        last = head - 2 if tokens[head - 1].text == "then" else head - 1
        pad = pad[:len(pad) - len(pad.lstrip())] + "  "
        src.replace(tokens[last].end, tokens[head].start, "\n" + pad)
    return pad


def _fallback(src, rows, token, op, span):
    file, (first, (marker, (last, binds))) = span
    if not binds and op == "return":
        return
    at = _offset(src, (file, first))
    start = _offset(src, (file, marker))
    end = src.text.find("\n", _offset(src, (file, (last, 1))))
    if end < 0:
        end = len(src.text)
    line = src.position(at)[0]
    pad = src.text[src.offset(line):at]
    arm = bool(pad.strip())
    if arm:
        row = rows[line]
        head = next(i for i, t in enumerate(row) if t.start == at)
        pad = expand_arm(src, row, head, pad)
    if op != "return":
        row = rows[token.line]
        word = row[row.index(token) + 2] if token.text == "{" else token
        src.replace(token.start, word.end, op)

    # The old handler covered every initializer and ended with the binding.
    def fallback(render):
        declaration = render(at, start).rstrip()
        handler = render(token.start, end)
        body = "on fail " + handler + "\n" + pad + declaration
        return body if arm else "scope\n" + indent(pad + body, "  ")

    src.replace(at, end, fallback)


def _exits(src, rows, tokens):
    fallback = dict(src.trace("fallback"))
    forwarded = _forwarded_editors(src, rows, tokens)
    predicates = {offset: _offset(src, start) for offset, start in src.trace("predicates")}
    actions = defaultdict(set)
    bodies = set()
    expressions = {pos for pos, _ in src.trace("worker_expression")}
    blocks = {pos for pos, _ in src.trace("worker_block")}
    for offset, (op, declaration) in src.trace("returns"):
        # Generated lookup workers inherit the catalog header as their site.
        if src.position(offset)[0] in src.catalogs:
            continue
        parent = _offset(src, declaration)
        editor = parent in tokens and tokens[parent].text == "edit"
        token = tokens.get(offset)
        if op == "inline" and parent in blocks and token:
            op = "fail" if token.text == "fail" else "return"
        if op == "inline" or parent in expressions:
            if editor and token and token.text in ("return", "fail"):
                op = token.text
            else:
                bodies.add(offset)
                continue
        if token is None:
            src.review(offset, "locate the draft return in the expanded source")
            continue
        if editor:
            if op == "fail":
                op = "yield fail"
            elif parent not in forwarded:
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
        elif offset in fallback:
            _fallback(src, rows, token, op, fallback[offset])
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


def _stores(src, tokens, event):
    groups = defaultdict(set)
    for offset, sites in src.trace(event):
        groups[offset].add(tuple(_offset(src, site) for site in sites))
    for offset, arms in groups.items():
        if offset not in tokens or any(p not in tokens for arm in arms for p in arm):
            src.review(offset, "locate this conditional assignment in the expanded source")
            continue
        yield tokens[offset], [tuple(tokens[p] for p in arm) for arm in sorted(arms)]


def _frame_exits(src, tokens):
    """Keep the draft's chosen destinations and publish the whole row together."""
    exits = defaultdict(set)
    for start, (arm, end, fields) in src.trace("frame_exit"):
        if start not in tokens or tokens[start].text != "return":
            continue
        row = tuple((name, *(_offset(src, pos) for pos in sites)) for name, *sites in fields)
        exits[start].add((arm, _offset(src, end), row))
    starts = list(tokens) if exits else []
    for start, choices in exits.items():
        if len(choices) != 1:
            src.review(start, "expansions select different physical return slots")
            continue
        arm, end, row = choices.pop()
        action = "return" if arm == "ok" else "fail"

        left = [start] + [last for _, _, _, last in row]
        right = [first for _, _, first, _ in row] + [end]
        notes = "".join(comments(src, src.tokens[bisect_left(starts, a):bisect_right(starts, b)])
                        for a, b in zip(left, right))

        for _, _, first, last in row:
            # The draft exit reader also accepted move(place).
            value = src.tokens[bisect_left(starts, first):bisect_left(starts, last)]
            if value[0].text == "move" and len(value) > 1 and value[1].text == "(":
                src.replace(value[1].start, value[1].end, " ")
                src.replace(value[-1].start, value[-1].end, "")

        def write(render, row=row, action=action, notes=notes):
            if not row:
                return notes + action
            names, values = [], []
            for name, key, first, last in row:
                if key != first:
                    name = render(key, tokens[key].end)
                elif name in ("true", "false"):
                    name = f"`{name}`"
                names.append(name)
                values.append(render(first, last).strip())
            return notes + ", ".join(names) + " = " + ", ".join(values) + "\n" + action

        src.replace(start, end, write)


def rewrite(src):
    tokens = {t.start: t for t in src.tokens}
    rows = {n: list(group) for n, group in groupby(src.tokens, key=lambda t: t.line)}
    _frame_exits(src, tokens)
    _exits(src, rows, tokens)
    for dst, arms in _stores(src, tokens, "choices"):
        _assignment(src, dst, arms)
    for first, arms in _stores(src, tokens, "tupleConditions"):
        if len(arms) == 1:
            _tuple_update(src, first, *arms[0])
        else:
            src.review(first.start, "expansions differ in the tuple assignment they select")
