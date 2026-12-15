"""Preserve draft data names, field permissions and C product layouts."""
from itertools import pairwise
import re


def literal_table(row, k):
    return row[k].text == "table" and all(t.text != "static" for t in row[:k])


PRODUCTS = frozenset(("type", "record", "resource", "variant", "struct", "opaque", "host",
                      "packed", "bytefields", "codes", "table", "frame", "layouts"))
TYPED = ("type", "struct", "record", "resource", "variant", "host", "proc")


def type_rows(header, k, body):
    if header[k].text == "proc":
        body = [row for row in body if row[0].text in ("in", "locals")]
    return (header[k+2:], *body)


def _data_header(row, kind, at, hidden):
    """Group the authored words that expanded to the visibility and declaration keyword."""
    j = 0 if at is None else next(i for i, t in enumerate(row) if t.start == at)
    prefix = [row[0]._replace(text="private", end=row[j - 1].end)] if hidden else []
    end = name_end(row[j:])
    keyword = row[j]._replace(text=kind, end=end)
    return [*prefix, keyword, *(t for t in row[j + 1:] if t.start >= end)]


def scan(src):
    """Visit declaration scopes, skipping bodies such as interface members."""
    headers = {src.position(at)[0]: ("table", at, hidden) for at, hidden in src.trace("literal_tables")}
    ends = {src.position(at)[0] for at, _ in src.trace("table_ends")}
    # A family can supply either delimiter, including a composed name.
    for at, word in src.trace("frame_edge"):
        line = src.position(at)[0]
        if word == "frame":
            headers[line] = (word, None, False)
        else:
            ends.add(line)
    # The draft also locates delimiters in skipped branches. An actual
    # expansion of the same source row takes precedence.
    skipped = {}
    skipped_ends = set()
    for line, (word, (column, hidden)) in src.trace("inactive_data"):
        if word == "ambiguous":
            if line not in headers:
                raise ValueError(f"{src.path}:{line}: migrate a caller that selects this data declaration")
        elif word == "end":
            skipped_ends.add(line)
        elif word == "boundary":
            skipped[line] = None
        else:
            skipped[line] = (word, src.offset(line, column), hidden)
    scope = None
    rows = list(src.rows.values())
    i = 0
    while i < len(rows):
        row = rows[i]
        i += 1
        if row[0].column == 1:
            scope = row[0].line
        expanded = headers.get(row[0].line)
        selected = expanded or skipped.get(row[0].line)
        if selected:
            row = _data_header(row, *selected)
        k = 0
        while k < len(row) and row[k].text in {"private", "pub", "policy", "mobile", "sealed"}:
            k += 1
        if k == len(row):
            continue
        kind = row[k].text
        if src.braced:
            # `frame module` is a preamble. `frame(...)` is a value function
            # even when its parameter list starts on the next line.
            after = src.token_index[row[k].start] + 1
            if row[0] == src.tokens[0] or after < len(src.tokens) and src.tokens[after].text == "(":
                continue
        if kind == "static":
            k += 1
            kind = row[k].text
            if kind in {"for", "expand", "if", "else"}:
                continue
        # A closing bracket of a static-for header still introduces its body.
        if kind in {"family", "]"} or (k + 1 < len(row) and row[k + 1].text == ":"):
            continue
        first = i
        explicit, _ = src.code_blocks.get(row[0].line, (False, False))
        data = literal_table(row, k) or kind == "frame"
        if data or explicit:
            # Unindented data may contain names such as table or import.
            inputs = _data_inputs(src, scope, row[0].line) if data and not selected else None
            inferred = data and not expanded
            markers = ends if expanded else skipped_ends
            while i < len(rows) and (not inferred or _data_row(rows[i], row[0].column, kind, inputs, skipped)):
                cells = rows[i]
                i += 1
                if selected:
                    # A data parameter can itself be named end.
                    if cells[0].line in markers:
                        rows[i - 1] = [cells[0]._replace(text="end", end=cells[-1].end)]
                        break
                elif (len(cells) == 1 and cells[0].text == "end"
                        and (not explicit or cells[0].column == row[0].column)):
                    break
            else:
                if inferred:
                    raise ValueError(f"{src.path}:{row[0].line}: migrate a caller that supplies this {kind}'s closing marker")
        else:
            while i < len(rows) and rows[i][0].column > row[0].column:
                i += 1
        yield kind, (row, k, rows[first:i])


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


def _data_inputs(src, scope, line):
    names = {name for header, (name, _) in src.trace("template_formal") if header == scope}
    for loop in src.selectors:
        if src.tokens[loop["head"]].line < line <= src.tokens[loop["stop"] - 1].line:
            # The loop prefix also includes its optional position binder.
            names.update(t.text for t in src.tokens[loop["head"] + 2:loop["selector"] - 1])
    return names


def _data_row(cells, column, kind, inputs, skipped):
    # Without an expansion, a single substituted word could be a marker.
    # Do not discard it or take the closing row of a later raw worker.
    head = cells[0]
    if head.column < column or head.line in skipped:
        return False
    if inputs is None or name_end(cells) < cells[-1].end:
        return True
    if head.text in inputs or any(t.text == "{" for t in cells):
        return False
    return kind == "table" or head.text in {"end", "expose", "]"}


def indent_rows(src, head, body, *, flat=False):
    """Indent draft data rows and remove their closing marker, keeping any comment."""
    starts = [cells[0] for cells in body[:-1]]
    base = min((t.column for t in starts), default=head.column + 1)
    margin = head.column + 2 if base <= head.column else base
    if flat:
        margin = max(margin, max((t.column for t in starts), default=margin))
    for t in starts:
        # A static projection keeps its nested indentation. Numeric rows are peers.
        shift = margin - (t.column if flat else base)
        if shift:
            src.replace(t.start, t.start, " " * shift)
    end, = body[-1]
    start = src.offset(end.line)
    stop = src.text.find("\n", end.end) + 1 or len(src.text)
    if src.text[start:stop].strip() == src.text[end.start:end.end]:
        src.replace(start, stop, "")
    else:
        src.replace(end.start, stop, src.text[end.end:stop].lstrip(" \t"))


def rewrite(src):
    # In a compact call, 'edit field' is an argument mode. The draft
    # also used it for a record named edit followed by its first field.
    for row in src.rows.values():
        if (len(row) >= 3 and row[0].text in ("pack", "unpack") and row[1].text == "edit"
                and all(t.text.isidentifier() for t in row[2:])):
            src.replace(row[0].end, row[1].start, "(")
            for left, right in zip(row[1:], row[2:]):
                src.replace(left.end, right.start, ", ")
            src.replace(row[-1].end, row[-1].end, ")")
    for row, k, body in src.declarations():
        head, kind = row[0], row[k]
        table = literal_table(row, k)
        if kind.text == "frame":
            end = name_end(row[k + 1:])
            for i, field in enumerate(row):
                if field.start > end:
                    end = name_end(row[i:])
                    if ":" not in src.text[field.start:end]:
                        src.replace(end, end, ":vacant")
        if table and name_end(row[k + 1:]) == row[-1].end:
            # The draft kept only the width of a tagged numeric column.
            tag = None
            for t in body[0]:
                if t.text == "<":
                    tag = t.start
                elif t.text == ">" and tag is not None:
                    src.replace(tag, t.end, "")
                    tag = None
        if table or kind.text == "frame":
            indent_rows(src, head, body, flat=table)
        if kind.text == "codes" or table:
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
                note = src.text[head.end:row[1].start].rstrip()
                if note:
                    src.replace(kind.end, kind.end, note)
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
