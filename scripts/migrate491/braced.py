"""Keep draft frame operands and their nested edits while changing block layout."""
import re
from itertools import groupby

from . import interfaces
from .edits import comments, indent


def worker_blocks(src):
    """Lay out explicit worker blocks, retaining braces used as template holes."""
    if not src.trace("worker_block"):
        return {}
    ends = {pos for pos, _ in src.trace("block_end")}
    ts = src.tokens
    indices = {t.start: i for i, t in enumerate(ts)}
    blocks = {}
    for parent, sites in src.trace("worker_block"):
        braces = []
        for file, (line, col) in sites:
            path, line, col = src.authored(file, line, col)
            braces.append(src.offset(line, col) if path == src.path else None)
        if not braces or braces[0] not in indices:
            continue
        a = indices[braces[0]]
        b = next((indices[p] for p in reversed(braces) if p in indices and ts[indices[p]].text == "}"), None)
        if b is not None and ts[a].text == "{":
            blocks[a] = b, set(braces), parent
    end = -1
    delimiters = set()
    lines = set()
    for a, (b, braces, parent) in sorted(blocks.items()):
        if a < end or ts[b].start in ends and ts[a+1].line != ts[a].line:
            continue
        end = b
        pad = src.text[src.offset(src.position(parent)[0]):parent]
        pad = pad[:len(pad) - len(pad.lstrip())]
        block = [t for t in ts[a:b+1] if t.text not in ("{", "}") or t.start in braces]
        for t in block:
            if t.text in (";", "{", "}"):
                delimiters.add(t.start)
                lines.add(t.line)

        def body(render, block=block, pad=pad):
            return "\n" + indent(_layout(render, block, lambda x: x, "", False), pad)
        src.replace(ts[a-1].end, ts[b].end, body)
    return {n: [list(group) for boundary, group in groupby(row, lambda t: t.start in delimiters) if not boundary]
            for n, row in groupby(ts, lambda t: t.line) if n in lines}


def indented(src):
    """Project observed block delimiters onto indentation and lexical scopes."""
    ends = {pos for pos, _ in src.trace("block_end")}
    if not ends:
        return
    ts = src.tokens
    stack = []
    for i, t in enumerate(ts):
        if t.text == "{":
            stack.append(i)
        elif t.text == "}" and stack:
            j = stack.pop()
            if t.start not in ends:
                continue
            opening = ts[j]
            if ts[j + 1].line == opening.line:
                continue
            if j and ts[j - 1].line == opening.line:
                start = ts[j - 1].end
                if src.text[start:opening.start].strip():
                    start = opening.start
                src.replace(start, opening.end, "")
            elif j + 1 == i:
                src.replace(opening.start, opening.end, "_ := 0")
            else:
                # The draft aligned an anonymous block's body with its opener.
                begin, end = src.offset(opening.line + 1), src.offset(t.line)

                def scope(render, marker=opening.end, begin=begin, end=end):
                    return "scope" + render(marker, begin) + indent(render(begin, end), "  ")

                src.replace(opening.start, end, scope)
            start = src.offset(t.line)
            end = src.text.find("\n", t.end) + 1 or len(src.text)
            if src.text[start:end].strip() == "}":
                src.replace(start, end, "")
            else:
                src.replace(t.start, t.end, "")


def statements(tokens):
    for boundary, row in groupby(tokens, lambda t: t.text in (";", "{", "}")):
        if not boundary:
            yield list(row)


def declarations(tokens):
    """Split at the outer terminator. Effect rows are part of a header."""
    first = depth = 0
    for i, token in enumerate(tokens):
        if token.text == "{":
            if depth == 0:
                effect = i > 0 and tokens[i - 1].text == "!"
            depth += 1
        elif token.text == "}":
            depth -= 1
            if effect or (i + 1 < len(tokens) and tokens[i + 1].text == ";"):
                continue
        if depth == 0 and token.text in (";", "}"):
            yield tokens[first:i + 1]
            first = i + 1
    if first < len(tokens):
        yield tokens[first:]


def align_declaration(src, start):
    left = start
    while left and src.text[left - 1] in " \t":
        left -= 1
    if left and src.text[left - 1] not in "\n\r":
        src.replace(left, start, "\n")
    elif left < start:
        src.replace(left, start, "")


def _implicit(src, ts):
    """Shared slots keep their scope. Local first writes can bind directly."""
    vacant = {}
    by_start = {t.start: i for i, t in enumerate(ts)}
    for owner, slot in src.trace("assignments"):
        if not ts[0].start <= owner < ts[-1].end:
            continue
        _, (row, col) = slot["site"]
        start = src.offset(row, col)
        name, ty = slot["name"], slot["type"]
        i = by_start.get(start)
        if i is not None and not slot["shared"]:
            if ts[i].text == name and ts[i + 1].text == "=":
                eq = ts[i + 1]
                src.replace(eq.start, eq.end, ":=")
                continue
            if ts[i].text == name and ts[i - 1].text in ("(", ","):
                continue
        vacant[name] = ty
    return ", ".join(f"{name}:{ty}" for name, ty in vacant.items())


def _layout(render, ts, header, vacant, interface):
    lines = []
    depth = 0
    start = ts[0].start
    last_open = None

    def emit(text):
        lines.append("  " * depth + text)

    def flush(stop):
        nonlocal last_open
        group = render(start, stop).strip()
        if not group:
            return
        if not lines:
            if not any(c in group for c in ("//", "/*", "#")):
                group = re.sub(r"[ \t]*\r?\n\s*", " ", group)
            group = header(group)
        for part in group.split("\n"):
            text = part.strip()
            if not text:
                continue
            emit(text)
            if not text.startswith(("//", "/*", "#")):
                last_open = None

    for i, t in enumerate(ts):
        if t.text not in (";", "{", "}"):
            continue
        if t.start < start:
            continue
        flush(t.start)
        if t.text == "{":
            if depth and ts[i - 1].text in (";", "{", "}"):
                emit("scope")
            if ([s.text for s in ts[i + 1:i + 4]] == ["}", "else", "{"]
                    and re.fullmatch(r"\s*}\s*else\s*", render(t.end, ts[i + 3].start))):
                test = lines[-1].lstrip()
                if test.startswith("if try "):
                    lines[-1] = "  " * depth + "if !" + test[3:]
                    depth += 1
                    last_open = ts[i + 3]
                    start = last_open.end
                    continue
            depth += 1
            last_open = t
            if depth == 1 and vacant:
                emit("let " + vacant)
        elif t.text == "}":
            if last_open:
                emit("return" if depth == 1 and not interface else "_ := 0")
                last_open = None
            depth -= 1
        start = t.end
    flush(ts[-1].end)
    return "\n".join(lines)


def embedded_frame(src, ts, header, marker, pad):
    vacant = _implicit(src, ts)
    notes = comments(src, ts[:marker + 3])

    def body(render):
        text = _layout(render, ts[marker:-1], lambda _: header, vacant, False)
        text = text.replace("\n", "\n" + indent(notes, "  "), 1)
        trailing = render(ts[-2].end, ts[-1].start).strip()
        if trailing:
            text += "\n" + indent(trailing, "  ")
        return text.replace("\n", "\n" + pad)

    src.replace(ts[0].start, ts[-1].end, body)


def _alternatives(ts):
    first = depth = 0
    for i, t in enumerate(ts):
        depth += (t.text == "<") - (t.text == ">")
        if depth == 0 and t.text in {",", ";", "}"}:
            if first < i:
                yield ts[first:i]
            first = i + 1


def rewrite(src, ts, frames):
    start, end = ts[0].start, ts[-1].end
    modifier = ts[0].text
    keyword = ts[int(modifier in ("pub", "private", "policy"))]
    op = keyword.text
    rows = [r for r in frames if start <= src.offset(r["line"], r["column"]) < end]
    explicit = src.tokens[0].text == "frame"
    exported = modifier == "pub" or explicit and modifier != "private"
    visibility = "pub " if exported else ""
    if op in {"record", "variant", "resource", "host", "struct", "type", "mobile"} and len(rows) == 1:
        words = rows[0]["words"]
        if words[0] == "private":
            words = words[1:]
            if "record" in words[:2] or "variant" in words[:2]:
                visibility += "opaque "
        if op in {"struct", "record"} and any(t.text == "=" for t in ts):
            src.review(start, "preserve the record's field defaults")
            return
        src.replace(start, end, comments(src, ts) + visibility + " ".join(words))
        return
    if op == "import":
        src.replace(ts[-1].start, end, "")
        return
    if op not in {"fn", "proc", "interface", "impl", "dynamic", "extern", "signature"}:
        src.review(start, f"translate the {op} declaration")
        return

    sig = next((s for s in src.signatures if s["scope"] == "local"
                and start <= src.offset(s["declaration"]["line"], s["declaration"]["column"]) < end), None)
    spawn = exported and f"{src.path}:{ts[0].line}" in src.spawn
    marker = next((i for i, t in enumerate(ts) if t.text in ("{", ";")), len(ts))
    head = ts[:marker]
    if op == "proc":
        for left, slot, right in zip(head, head[1:], head[2:]):
            if (left.text, slot.text, right.text) == ("(", "-", ")"):
                src.replace(slot.start, slot.end, "")
    decl = head[int(modifier in ("pub", "private")):]
    named = op == "dynamic" and len(decl) > 2 and decl[2].text == "="
    if named and ts[marker].text == "{":
        eq = next(i for i, t in enumerate(head) if t.text == "=")
        name = head[eq - 1].text
        protocol = "".join(t.text for t in head[eq+1:])
        arms = []
        for label, _, *typ in _alternatives(ts[marker+1:]):
            arms.append(label.text + " value:" + "".join(t.text for t in typ))
        src.replace(start, end, comments(src, ts) + f"{visibility}variant {name} = " +
                    " | ".join(arms) + f"\nimpl {protocol} for {name}")
        return
    if op in {"interface", "impl"} or op == "dynamic" and not named:
        interfaces.braced(src, ts)
    if op == "fn" and sig and sig["kind"] == "physical":
        src.replace(keyword.start, keyword.end, "proc")
    elif op == "fn":
        arrow = next((i for i, t in enumerate(head) if t.text == "->"), None)
        if arrow and sig and len(sig["success"]) == 1 and not sig["success"][0]["name"]:
            out = arrow + 1 + int(head[arrow + 1].text == ":")
            src.replace(head[arrow - 1].end, head[out].start, ":")
        marker_ = next((t for t in reversed(head) if t.text in ("=", "=>")), None)
        if marker_ and marker_.text == "=" and ts[marker].text == ";":
            src.replace(marker_.start, marker_.end, "=>")

    def header(text):
        if op not in {"impl", "signature"}:
            text = visibility + text.removeprefix("pub ").removeprefix("private ")
        if op == "extern":
            text = re.sub(r"(\w+)(?=[<(])", r"fn \1", text, count=1)
        if spawn:
            before, sep, expr = text.partition("=>")
            text = before.rstrip() + " !{spawn}" + (" =>" + expr if sep else "")
        return text

    vacant = _implicit(src, ts) if op in {"fn", "proc"} else ""
    src.replace(start, end, lambda render: _layout(render, ts, header, vacant, op == "interface"))
