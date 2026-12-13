"""Preserve draft data names, field permissions and C product layouts."""
from itertools import groupby, pairwise
import re


def literal_table(row, k):
    return row[k].text == "table" and all(t.text != "static" for t in row[:k])


def declarations(src):
    """Visit declaration scopes, skipping bodies such as interface members."""
    rows = [list(row) for _, row in groupby(src.tokens, key=lambda t: t.line)]
    i = 0
    while i < len(rows):
        row = rows[i]
        i += 1
        k = 0
        while k < len(row) and row[k].text in {"private", "mobile", "sealed"}:
            k += 1
        if k == len(row):
            continue
        kind = row[k].text
        if kind == "static":
            k += 1
            kind = row[k].text
            if kind in {"for", "expand"}:
                continue
        # A closing bracket of a static-for header still introduces its body.
        if kind in {"family", "]"} or (k + 1 < len(row) and row[k + 1].text == ":"):
            continue
        first = i
        explicit, _ = src.code_blocks.get(row[0].line, (False, False))
        if literal_table(row, k) or kind == "frame" or explicit:
            # Unindented data may contain names such as table or import.
            while i < len(rows):
                cells = rows[i]
                i += 1
                if (len(cells) == 1 and cells[0].text == "end"
                        and (not explicit or cells[0].column == row[0].column)):
                    break
        else:
            while i < len(rows) and rows[i][0].column > row[0].column:
                i += 1
        if kind in {"type", "record", "resource", "variant", "struct", "opaque", "host", "packed", "bytefields", "codes", "table", "frame", "layouts"}:
            yield row, k, rows[first:i]


def name_end(tokens):
    """Angle brackets and template substitutions can contain whitespace."""
    depth = 0
    end = tokens[0].start
    for t in tokens:
        if t.start > end and not depth:
            break
        depth += t.text.count("<") + t.text.count("{") - t.text.count(">") - t.text.count("}")
        end = t.end
    return end


def indent_rows(src, head, body):
    """Indent draft data rows and remove their closing marker, keeping any comment."""
    # Shift the whole block so a static projection keeps its nested indentation.
    base = min((cells[0].column for cells in body[:-1]), default=head.column + 1)
    if base <= head.column:
        shift = " " * (head.column + 2 - base)
        for cells in body[:-1]:
            src.replace(cells[0].start, cells[0].start, shift)
    end, = body[-1]
    start = src.offset(end.line)
    stop = src.text.find("\n", end.end) + 1 or len(src.text)
    if src.text[start:stop].strip() == "end":
        src.replace(start, stop, "")
    else:
        src.replace(end.start, stop, src.text[end.end:stop].lstrip(" \t"))


def rewrite(src):
    # In a compact call, 'edit field' is an argument mode. The draft
    # also used it for a record named edit followed by its first field.
    for _, tokens in groupby(src.tokens, key=lambda t: t.line):
        row = list(tokens)
        if (len(row) >= 3 and row[0].text in ("pack", "unpack") and row[1].text == "edit"
                and all(t.text.isidentifier() for t in row[2:])):
            src.replace(row[0].end, row[1].start, "(")
            for left, right in zip(row[1:], row[2:]):
                src.replace(left.end, right.start, ", ")
            src.replace(row[-1].end, row[-1].end, ")")
    for row, k, body in declarations(src):
        head, kind = row[0], row[k]
        if kind.text == "frame":
            indent_rows(src, head, body)
            continue
        table = literal_table(row, k)
        if table:
            indent_rows(src, head, body)
        if kind.text == "codes" or (table and body[0][0].text == "columns"):
            # Draft Surface lexing split 0Xf into 0 and Xf.
            for cells in [row, *body]:
                for zero, suffix in pairwise(cells):
                    if zero.text == "0" and zero.end == suffix.start and re.fullmatch(r"X[0-9a-fA-F]*", suffix.text):
                        src.replace(suffix.start, suffix.start + 1, "x")
        if kind.text == "layouts":
            _, name, *pairs = src.text[head.start:row[-1].end].split()
            indent = " " * (head.column + 1)
            cells = ", ".join(pair.replace(":", " ") for pair in pairs)
            src.replace(head.start, row[-1].end, f"pub static table {name}\n{indent}{cells}")
            continue
        if kind.text == "packed":
            # The draft stripped product modifiers and published the layout.
            src.replace(head.start, kind.start, "pub ")
            continue
        if kind.text == "type" and len(row) > k + 2:
            end = name_end(row[k+1:])
            marker = next((t for t in row if t.start >= end), None)
            if marker and marker.text == "packed":
                src.replace(kind.start, kind.end, "packed")
                src.replace(end, marker.end, "")
        if head.text == "private":
            if kind.text in {"type", "table"}:
                src.replace(head.start, row[1].start, "")
            else:
                modifier = "pub" if kind.text == "resource" else "pub opaque"
                src.replace(head.start, head.end, modifier)
        else:
            src.replace(head.start, head.start, "pub ")
        if kind.text == "variant" and not any(t.text == "=" for t in row):
            end = name_end(row[k+1:])
            for marker in ("anchored", "via"):
                rest = [t for t in row if t.start > end]
                if not rest or rest[0].text != marker:
                    break
                end = name_end(rest[1:])
            src.replace(end, end, " =")
        if kind.text != "struct":
            continue
        src.replace(kind.start, kind.end, "record")
        name = name_end(row[k+1:])
        src.replace(name, name, " repr C")
        if body:
            tail = body[-1][-1].end
            end = src.text.find("\n", tail)
            end = len(src.text) if end < 0 else end
            indent = src.text[src.offset(body[0][0].line):body[0][0].start]
            prefix = "\n" + indent
            if src.text[end-1:end] == "\r":
                end -= 1
                prefix = "\r" + prefix
        else:
            end, prefix = row[-1].end, " "
        src.replace(end, end, prefix + "derive copy forget", order=1)
