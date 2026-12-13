"""Make draft integer tests explicit and preserve comparison grouping."""
from bisect import bisect_right


def _groups(tokens):
    pairs, columns, stack = {}, {}, []
    for i, t in enumerate(tokens):
        if t.text in ("(", "[", "{"):
            stack.append(i)
        elif t.text in (")", "]", "}") and stack:
            start = stack.pop()
            pairs[start], pairs[i] = i, start
            if (t.text == "]" and start and tokens[start - 1].text in ("any", "all")
                    and tokens[start - 1].end < tokens[start].start):
                for j in range(start + 1, i):
                    columns[j] = start - 1
    return pairs, columns


def _extent(tokens, pairs, first, last):
    """The checked expression retains operators and operands, but drops grouping marks."""
    for i in range(first, last + 1):
        j = pairs.get(i, i)
        first, last = min(first, j), max(last, j)
    while last + 1 < len(tokens) and tokens[last].end == tokens[last + 1].start:
        mark = tokens[last + 1].text
        if mark in ("(", "[") and last + 1 in pairs:
            last = pairs[last + 1]
        elif mark == "<":
            # Only the call name survives for f<T>() with no operands.
            close = last + 1
            depth = 1
            while depth > 0 and close + 1 < len(tokens) and tokens[close + 1].line == tokens[last].line:
                close += 1
                depth += {"<": 1, ">": -1, ">>": -2}.get(tokens[close].text, 0)
            if depth or close + 1 not in pairs or tokens[close + 1].text != "(":
                break
            last = pairs[close + 1]
        elif mark in (".", "::"):
            last += 2
        elif mark == "?":
            last += 1
        else:
            break
    while first and pairs.get(first - 1) == last + 1:
        first, last = first - 1, last + 1
    return first, last


def _rewrite(src, tokens, pairs, first, last, kind):
    start, stop = tokens[first].start, tokens[last].end
    if kind == "group":
        if not (tokens[first].text == "(" and pairs.get(first) == last):
            src.replace(start, stop, lambda render: "(" + render(start, stop) + ")")
        return
    negated = first and tokens[first - 1].text == "!" and kind != "column"
    begin = first - 1 if negated else first
    # A new comparison replacing unary ! may itself be an operand.
    tight = {"!", "~", "*", "*%", "/", "%", "+", "+%", "-", "-%", "<<", ">>",
             "<<%", ">>%", "&", "^", "|", "in", "==", "!=", "<", "<=", ">", ">="}
    group = negated and (begin and tokens[begin - 1].text in tight or
                         last + 1 < len(tokens) and tokens[last + 1].text in tight)

    def replacement(render):
        old = render(start, stop)
        if tokens[first].text == "if":
            old = "(" + old + ")"
        result = old + (" == 0" if negated else " != 0")
        return "(" + result + ")" if group else result

    src.replace(tokens[begin].start, stop, replacement)


def rewrite(src):
    events = src.trace("conditions")
    if not events:
        return
    tokens = src.tokens
    starts = [t.start for t in tokens]
    pairs, columns = _groups(tokens)
    edits = set()
    for offset, (kind, file, sites) in events:
        places = [src.authored(file, line, col) for line, col in sites]
        if any(path != src.path for path, _, _ in places):
            src.review(offset, "The operands of this predicate come from different source files")
            continue
        positions = [bisect_right(starts, src.offset(row, col)) - 1 for _, row, col in places]
        first, last = min(positions), max(positions)
        if first in columns:
            first = columns[first]
            last = max(last, pairs[first + 1])
            kind = "column"
        first, last = _extent(tokens, pairs, first, last)
        edits.add((first, last, kind))
    for first, last, kind in sorted(edits):
        _rewrite(src, tokens, pairs, first, last, kind)
