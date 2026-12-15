"""Preserve byte offsets selected by the draft packed-field reader and writer."""
from collections import defaultdict


WIDTHS = {"u16", "u24", "u32", "u48", "u64", "f32", "f64"}
LAYOUTS = {w + order for w in WIDTHS for order in ("le", "be")}


def subscripts(src, inside):
    """Locate resolved coordinates and selectors that still need a checked unit."""
    enclosing, explicit, possible = {}, set(), set()
    tokens, groups = src.tokens, []
    formals = {(line, name) for line, (name, _) in src.trace("template_formal")}
    header = None
    ordered = -1
    for i, token in enumerate(tokens):
        t = token.text
        if token.column == 1:
            header = token.line
        bracket = groups[-1][1] if groups else None
        if token.start in inside:
            enclosing[token.start] = bracket
        if t in ("[", "("):
            groups.append((i, token.start if t == "[" else bracket))
            if t == "[" and i >= 2:
                tag = tokens[i - 1].text
                direct = tokens[i - 2].text == "." and (tag in LAYOUTS or (header, tag) in formals)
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
    events = {(site, origin, *mode) for site, (origin, mode) in src.trace("byte_index")}
    # Place declarations and frame operands locate the expression inside
    # the brackets. Ordinary loads and stores locate the opening bracket.
    inside = {site for site, _, _, _, inner in events if inner}
    enclosing, explicit, possible = subscripts(src, inside)

    modes = defaultdict(set)
    for site, origin, kind, byte, inner in sorted(events):
        opening = enclosing.get(site) if inner else site
        if opening is None or src.text[opening:opening + 1] != "[":
            if byte:
                src.review(site, "locate the generated packed byte offset and mark it with @")
            continue
        modes[opening].add((origin, kind, byte))

    # A generated label can stand for either a column or a whole
    # projection such as text.u16le. Only the column itself counts cells.
    if possible:
        from .columns import OPEN_INDEX
        from .numbers import observed_instance
        from .templates import NAME, expand_name
        for pos, (site, (rows, (role, field, _))) in src.trace("row_code"):
            if role != "field" or not (term := NAME.match(src.text, pos)):
                continue
            index = OPEN_INDEX.match(src.text, term.end())
            if index and (opening := index.end() - 1) in possible:
                env, _ = observed_instance(src, *site, pos, rows)
                if expand_name(term[0], env)[1] == field:
                    modes[opening].add((site, "read", False))

    for opening in sorted(possible - modes.keys()):
        src.review(opening, "the draft did not resolve this index. Include a caller that expands it "
                   "or check whether it needs a byte offset [@i]")

    for opening, uses in modes.items():
        # A compound store generates a byte read at the same expanded
        # coordinate. A read in another expansion has its own unit.
        writes = {origin for origin, kind, _ in uses if kind == "write"}
        units = {byte for origin, kind, byte in uses if kind != "read" or origin not in writes}
        if len(units) != 1:
            src.review(opening, "this index counts bytes in some expansions and cells in others. "
                       "Pass each indexed expression as a separate argument")
        elif True in units and opening not in explicit:
            src.replace(opening, opening + 1, "[@")
