"""Preserve the first input's extent and inherited item modes in draft loops."""
from itertools import groupby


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


def rewrite(src):
    if src.braced:
        return
    for _, line in groupby(src.tokens, key=lambda t: t.line):
        if next(line).text != "for":
            continue
        parts = list(_parts(line))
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
