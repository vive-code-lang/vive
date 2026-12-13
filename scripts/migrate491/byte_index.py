"""Preserve byte offsets selected by the draft packed-field reader and writer."""
from collections import defaultdict


def rewrite(src):
    events = {(site, *mode) for site, mode in src.trace("byte_index")}
    if not events:
        return
    # Place declarations and frame operands locate the expression inside
    # the brackets. Ordinary loads and stores locate the opening bracket.
    inside = {site for site, _, _, inner in events if inner}
    enclosing = {}
    explicit = set()
    stack = []
    for i, token in enumerate(src.tokens):
        if token.start in inside and stack:
            enclosing[token.start] = stack[-1]
        if token.text == "[":
            stack.append(token.start)
        elif token.text == "@" and i and src.tokens[i - 1].text == "[":
            explicit.add(src.tokens[i - 1].start)
        elif token.text == "]" and stack:
            stack.pop()

    modes = defaultdict(set)
    for site, kind, byte, inner in sorted(events):
        opening = enclosing.get(site) if inner else site
        if opening is None or src.text[opening:opening + 1] != "[":
            if byte:
                src.review(site, "locate the generated packed byte offset and mark it with @")
            continue
        modes[opening].add((kind, byte))

    for opening, uses in modes.items():
        # A compound store generates a read at its computed byte offset.
        # The store retains the unit of the authored index.
        units = {byte for kind, byte in uses if kind == "write"} or {byte for _, byte in uses}
        if len(units) != 1:
            src.review(opening, "this index counts bytes in some expansions and cells in others")
        elif True in units and opening not in explicit:
            src.replace(opening, opening + 1, "[@")
