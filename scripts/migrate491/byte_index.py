"""Preserve byte offsets selected by the draft packed-field reader and writer."""
from collections import defaultdict


WIDTHS = {"u16", "u24", "u32", "u48", "u64", "f32", "f64"}
LAYOUTS = {w + order for w in WIDTHS for order in ("le", "be")}


def subscripts(tokens, inside):
    """Locate resolved coordinates and selectors that still need a checked unit."""
    enclosing, explicit, possible = {}, set(), set()
    groups, labels = [], set()
    header = None
    ordered = -1
    for i, token in enumerate(tokens):
        t = token.text
        if token.column == 1:
            header = token.line if t in ("fragment", "family") else None
            labels.clear()
        elif token.line == header and t.isidentifier():
            labels.add(t)
        bracket = groups[-1][1] if groups else None
        if token.start in inside:
            enclosing[token.start] = bracket
        if t in ("[", "("):
            groups.append((i, token.start if t == "[" else bracket))
            if t == "[" and i >= 2:
                tag = tokens[i - 1].text
                direct = tokens[i - 2].text == "." and (tag in LAYOUTS or tag in labels)
                generated = (i >= 4 and tokens[i - 4].text == "." and
                             tokens[i - 3].text == "{" and tokens[i - 1].text == "}")
                if direct or generated or ordered == i:
                    possible.add(token.start)
        elif t in ("]", ")") and groups:
            j, _ = groups.pop()
            if t == ")" and j >= 2 and tokens[j - 2].text == "." and tokens[j - 1].text in WIDTHS:
                ordered = i + 1
        elif t == "@" and i and tokens[i - 1].text == "[":
            explicit.add(bracket)
        elif t in (",", "..") and groups:
            # Only a separator at bracket depth denotes a window.
            possible.discard(tokens[groups[-1][0]].start)
    return enclosing, explicit, possible - explicit


def rewrite(src):
    events = {(site, *mode) for site, mode in src.trace("byte_index")}
    # Place declarations and frame operands locate the expression inside
    # the brackets. Ordinary loads and stores locate the opening bracket.
    inside = {site for site, _, _, inner in events if inner}
    enclosing, explicit, possible = subscripts(src.tokens, inside)

    modes = defaultdict(set)
    for site, kind, byte, inner in sorted(events):
        opening = enclosing.get(site) if inner else site
        if opening is None or src.text[opening:opening + 1] != "[":
            if byte:
                src.review(site, "locate the generated packed byte offset and mark it with @")
            continue
        modes[opening].add((kind, byte))

    for opening in sorted(possible - modes.keys()):
        src.review(opening, "the draft did not resolve this index. Include a caller that expands it "
                   "or check whether it needs a byte offset [@i]")

    for opening, uses in modes.items():
        # A compound store generates a read at its computed byte offset.
        # The store retains the unit of the authored index.
        units = {byte for kind, byte in uses if kind == "write"} or {byte for _, byte in uses}
        if len(units) != 1:
            src.review(opening, "this index counts bytes in some expansions and cells in others")
        elif True in units and opening not in explicit:
            src.replace(opening, opening + 1, "[@")
