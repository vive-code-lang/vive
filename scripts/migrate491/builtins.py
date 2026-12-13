"""Shorten Surface type names and lowercase resolved word conversions."""
from itertools import groupby

from .signatures import headers


def type_args(row, opening):
    """Locate the array count and the closing bracket, including half of >>."""
    depth = 1
    comma = None
    for i in range(opening + 1, len(row)):
        token = row[i]
        if token.text == "<":
            depth += 1
        elif token.text == "," and depth == 1:
            comma = token.start
        elif token.text in (">", ">>"):
            depth -= len(token.text)
            if depth <= 0:
                # A procedure named ref can have explicit type arguments.
                if depth == 0 and i + 1 < len(row) and row[i + 1].text == "(":
                    return None
                return comma, token.end + depth - 1
    return None


def spell(kind, start, comma, end):
    def short(render):
        if kind == "array":
            return render(start, comma).strip() + "[" + render(comma + 1, end).strip() + "]"
        item = render(start, end).strip()
        return "&" + item if kind == "ref" else item + "[]"
    return short


def rewrite_types(src):
    kinds = {"ref", "slice", "array"}
    if not any(t.text in kinds for t in src.tokens):
        return
    physical = {h.tokens[0].line for h in headers(src) if h.physical}
    column = None
    for line, tokens in groupby(src.tokens, key=lambda tk: tk.line):
        row = list(tokens)
        if column is not None and row[0].column > column:
            continue
        # Inline assembly has no logical signature trace.
        raw = any(a.text in ("asm", "extern") and b.text == "proc"
                  for a, b in zip(row[:2], row[1:3]))
        column = row[0].column if raw or line in physical else None
        if column is not None or row[0].text == "locals":
            continue
        for i in range(1, len(row) - 1):
            previous, name, opening = row[i-1:i+2]
            if name.text not in kinds or opening.text != "<":
                continue
            if previous.text not in {":", "&", "<", ",", "->", "anchored"}:
                if previous.text != "=" or not any(t.text == "type" for t in row[:i]):
                    continue
            span = type_args(row, i + 1)
            if span is None:
                continue
            comma, end = span
            if (comma is not None) != (name.text == "array"):
                continue
            if comma is not None and src.text[comma+1:end].strip() == "prefix":
                continue
            src.replace(name.start, end + 1, spell(name.text, opening.end, comma, end))


def rewrite(src):
    rewrite_types(src)
    sites = set(map(tuple, src.trace("builtins")))
    if not sites:
        return
    names = {t.start: t.end for t in src.tokens if t.text in ("Word", "`Word`")}
    for offset, builtin in sorted(sites):
        if not builtin:
            continue
        if (offset, False) in sites:
            src.review(offset, "Word names different declarations across expansions")
        elif offset in names:
            src.replace(offset, names[offset], "word")
        else:
            src.review(offset, "spell the generated Word conversion as word")
