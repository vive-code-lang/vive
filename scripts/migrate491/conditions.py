"""Make draft integer tests explicit and preserve comparison grouping."""
from bisect import bisect_right
from collections import defaultdict

from .numbers import static_digits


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


def _extent(tokens, pairs, first, last, kind):
    """Recover grouping and selectors collapsed by row substitution or code lookup."""
    for i in range(first, last + 1):
        j = pairs.get(i, i)
        first, last = min(first, j), max(last, j)
    while last + 1 < len(tokens) and tokens[last].end == tokens[last + 1].start:
        mark = tokens[last + 1].text
        if mark in ("(", "[") and last + 1 in pairs:
            last = pairs[last + 1]
        elif mark == "{" and pairs.get(last + 1) == last + 3:
            last += 3
        elif tokens[last].text == "}" and (mark.isidentifier() or mark.isdigit()):
            last += 1
        elif mark in (".", "::"):
            last += 2
        elif mark == ":" and tokens[last + 2].text == ":":
            last += 3
        elif mark == "?":
            last += 1
        else:
            break
    while first and pairs.get(first - 1) == last + 1:
        # Convert inside a sole argument or index. Its delimiters belong to the caller.
        if kind in ("word", "indicator", "staticDigit") and tokens[first - 1].text != "{":
            break
        first, last = first - 1, last + 1
    return first, last


def _rewrite(src, tokens, pairs, first, last, kind):
    start, stop = tokens[first].start, tokens[last].end
    if kind == "word":
        src.replace(start, stop, lambda render: "word(" + render(start, stop) + ")", order=-1)
        return
    if kind == "indicator":
        # Keep an untyped constant, or avoid a shadowed word conversion.
        src.replace(start, stop, lambda render: f"(if {render(start, stop)} then 1 else 0)", order=-1)
        return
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
        if old in ("0", "1"):
            return "true" if (old == "1") != bool(negated) else "false"
        if tokens[first].text == "if":
            old = "(" + old + ")"
        result = old + (" == 0" if negated else " != 0")
        return "(" + result + ")" if group else result

    src.replace(tokens[begin].start, stop, replacement)


def _locations(src):
    # Assembly and declaration selectors run before row expansion.
    for kind, _, sites, _ in src.trace("conditions_raw"):
        yield kind, [src.offset(row, col) for row, col in sites], None
    for offset, (kind, file, sites, parent) in src.trace("conditions"):
        argument = parent and src.authored(file, *parent) != src.authored(file, *parent, argument=True)
        places = [src.authored(file, row, col, argument=argument) for row, col in sites]
        if any(path != src.path for path, _, _ in places):
            src.review(offset, "The operands of this predicate come from different source files")
            continue
        yield kind, [src.offset(row, col) for _, row, col in places], (src.locate(file), sites[0][0])


def rewrite(src):
    if not src.trace("conditions") and not src.trace("conditions_raw"):
        return
    tokens = src.tokens
    starts = [t.start for t in tokens]
    pairs, columns = _groups(tokens)
    edits = set()
    atoms, owners = {}, defaultdict(set)
    for kind, sites, owner in _locations(src):
        positions = [bisect_right(starts, offset) - 1 for offset in sites]
        first, last = min(positions), max(positions)
        if first in columns and kind == "test":
            first = columns[first]
            last = max(last, pairs[first + 1])
            kind = "column"
        first, last = _extent(tokens, pairs, first, last, kind)
        if kind == "staticDigit":
            names = [i for i in range(first, last+1) if tokens[i].text not in ("(", ")", "{", "}")]
            if len(names) == 1:
                i, = names
                atoms[first, last] = i
                owners[i].add(owner)
        edits.add((first, last, kind))
    supplied = static_digits(src, owners) if owners else set()
    for first, last, kind in sorted(edits):
        if kind == "staticDigit":
            if atoms.get((first, last)) in supplied:
                continue
            kind = "indicator"
        _rewrite(src, tokens, pairs, first, last, kind)
