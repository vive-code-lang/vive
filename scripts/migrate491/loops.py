"""Preserve draft loop selections, extents and inherited item modes."""
from bisect import bisect_left, bisect_right

from .edits import comments


def _join(src, header):
    """Move comments before a header that must fit on one logical line."""
    depth = 0
    notes = []
    for left, right in zip(header, header[1:]):
        depth += (left.text == "(") - (left.text == ")")
        if depth or left.line == right.line:
            continue
        src.replace(left.end, right.start, " ")
        if note := comments(src, (left, right)):
            notes.append(note)
    if notes:
        head = header[0]
        margin = " " * (head.column - 1)
        src.replace(head.start, head.start, margin.join([*notes, ""]))


def _selections(src):
    ts = src.tokens
    static = set()
    for pos, (last, table) in src.trace("static_headers"):
        start = bisect_left(ts, src.offset(*pos), key=lambda t: t.start)
        end = bisect_right(ts, last, lo=start, key=lambda t: t.line)
        header = ts[start:end]
        static.update(t.start for t in header[1:] if t.text == "for")
        if not table:
            _join(src, header)
    return static


def _parts(row):
    """Keep opened fields, name substitutions and collection paths together."""
    part = []
    depth = 0
    for t in row:
        if part and not depth:
            prev = part[-1]
            connected = (t.text in ("(", ".") or prev.text in ("..", ".", "&") or
                         (prev.end == t.start and (t.text == "{" or prev.text == "}")))
            if not connected:
                yield part
                part = []
        depth += (t.text in ("(", "{")) - (t.text in (")", "}"))
        part.append(t)
    if part:
        yield part


def _extend(src, first, last):
    # The extent counts complete elements, including for an endian view.
    path = first[1:] if first[0].text == "&" else first
    start, end = path[0].start, last[-1].end
    src.replace(start, end, lambda render:
                render(start, end) + " over .." + render(start, path[-1].end) + ".len")


def rewrite(src, rows):
    static = _selections(src)
    for row in rows:
        if row[0].text != "for" or row[0].start in static:
            continue
        if row[0].line != row[-1].line:
            _join(src, row)
        parts = list(_parts(row[1:]))
        words = [p[0].text if len(p) == 1 else None for p in parts]
        i = 2 if words[1:2] == [","] else 0
        if "in" not in words[i+1:]:
            continue
        split = words.index("in", i+1)
        mode, count = None, 0
        while i < split:
            if words[i] in ("set", "place") and i+1 < split:
                mode = words[i]
                i += 1
            elif mode:
                at = parts[i][0].start
                src.replace(at, at, mode + " ")
            count += 1
            i += 1
        if count < 2:
            continue
        last = split + count
        if last >= len(parts):
            src.review(parts[0][0].start, "resolve generated loop inputs before choosing an extent")
        elif words[last+1:last+2] != ["over"]:
            _extend(src, parts[split+1], parts[last])
