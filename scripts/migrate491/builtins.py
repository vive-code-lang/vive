"""Shorten type annotations and lowercase resolved word conversions."""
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


def layout_operand(row):
    """A raw layout query takes a destination and then a Core type."""
    op = 2 if len(row) > 1 and row[1].text == ":" else 0
    head = "".join(t.text for t in row[op:op+3])
    if (head in ("type.size", "type.align", "type.all_bits_valid")
            and len(row) > op + 4 and row[op+2].end < row[op+3].start):
        i = op + 4
        while i < len(row) and row[i-1].end == row[i].start:
            i += 1
        return i


def dotted_slice(src, row, i, kind, sites, operand):
    """A draft host field always binds the element after the dot.
    Other slots can instead name a record from a module aliased as slice.
    """
    previous, name, dot = row[i-1:i+2]
    if not (i == operand or previous.text in (":", "->", "anchored") and (kind or name.start in sites)
            or previous.text == "=" and any(t.text == "type" for t in row[:i])
            or previous.text == "<" and row[i-2].start in sites):
        return
    j = i + 2
    while j + 2 < len(row) and row[j+1].text == ".":
        j += 2
    path = "".join(t.text for t in row[i:j+1])
    if kind != "host" and path in src.bindings["qualifiedSlices"]:
        return
    end = row[j].end
    if j + 1 < len(row) and row[j+1].text == "<":
        _, last = type_args(row, j + 1)
        end = last + 1

    def render_slice(render):
        item = (render(name.end, dot.start) + render(dot.end, end)).strip()
        return f"slice<{item}>" if kind == "proc" else item + "[]"
    src.replace(name.start, end, render_slice)
    return i + 2


def slice_roles(src, signature):
    """Use Core's angle spelling to compare draft roles with the new frame."""
    def storage(ty):
        value, sep, parent = ty.partition("@")
        if value.startswith("slice.") and value.partition("<")[0] not in src.bindings["qualifiedSlices"]:
            return "slice<" + value[6:] + ">" + sep + parent
        return ty

    def slot(text):
        name, colon, ty = text.partition(":")
        return name + colon + storage(ty)

    fields = {edge: [dict(r, type=storage(r["type"])) for r in signature[edge]]
              for edge in ("parameters", "success", "failure")}
    if "frame" in signature:
        fields["frame"] = {edge: list(map(slot, slots)) for edge, slots in signature["frame"].items()}
    return dict(signature, **fields)


def rewrite_types(src):
    kinds = {"ref", "slice", "array"}
    if not any(t.text in kinds for t in src.tokens):
        return
    declarations = headers(src)
    physical = {h.tokens[0].line for h in declarations if h.physical}
    sites = {pos for pos, (_, name) in src.trace("syntax_read") if name.startswith(("slice.", "<slice."))}
    sites.update(t.start for h in declarations for t in h.tokens if t.text == "slice")
    column = None
    for line, tokens in groupby(src.tokens, key=lambda tk: tk.line):
        row = list(tokens)
        if column is None or row[0].column <= column:
            intro = [t.text for t in row[:3] if t.text not in ("pub", "private")]
            assembly = intro[:2] in (["asm", "proc"], ["extern", "proc"])
            kind = "proc" if assembly or line in physical else (
                intro[0] if intro and intro[0] in ("host", "record", "struct", "variant", "places") else None)
            column = row[0].column if kind else None
        operand = layout_operand(row)
        slots = row[0].text == "locals" or kind == "proc" and row[0].column == column
        context = "proc" if operand else "slots" if slots else kind
        element = None
        for i in range(1, len(row) - 1):
            previous, name, opening = row[i-1:i+2]
            if name.text == "slice" and opening.text == ".":
                element = dotted_slice(src, row, i, context, sites, operand)
            if context == "proc" or name.text not in kinds or opening.text != "<":
                continue
            if i != element and previous.text not in {":", "&", "<", ",", "->", "anchored"}:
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
