"""Retain draft arithmetic widths with explicit conversions at the original use."""
from itertools import groupby
from pathlib import Path
import re


def _shared_results(src):
    # Preserve an update on refusal by binding the producer directly.
    bindings = {}
    for start, (direct, (file, points)) in src.trace("word_call"):
        spans = bindings.setdefault(start, set())
        if not direct:
            spans.add(None)
            continue
        source = src.files.get(Path(file), src)
        coords = [source.authored(file, *point) for point in points or []]
        if not coords or any(path != src.path for path, _, _ in coords):
            src.review(start, "bind the inner call to preserve its result on refusal")
            continue
        a, b, end = (src.offset(line, col) for _, line, col in coords)
        if not start < a < b < end:
            src.review(start, "locate the inner call before expansion")
            continue
        spans.add((a, b, end))
    for start, spans in bindings.items():
        if len(spans) > 1:
            src.review(start, "expansions differ in the result they publish on refusal")
        elif spans and None not in spans:
            a, b, end = spans.pop()
            src.replace(start, end, lambda render, a=a, b=b: render(a, b))


def _raw_literals(src):
    """Map raw suffixes to the original initializer for a static alias, or None for a selector."""
    ends = {}
    scope = []
    for _, cells in groupby(src.tokens, key=lambda t: t.line):
        row = list(cells)
        indent = row[0].column
        while scope and scope[-1][0] > indent:
            scope.pop()
        names = {name: raw for _, name, raw in scope}
        for i, t in enumerate(row):
            if i and t.text == "bits" and row[i-1].text == ".":
                ends[t.end] = None
            elif names.get(t.text):
                ends[t.end] = names[t.text]
            elif i and t.text in (")", "}") and row[i-1].end in ends:
                ends[t.end] = ends[row[i-1].end]
        if row[0].text == "static" and len(row) >= 4:
            k = 2 if row[1].text == "let" else 1
            braced = row[k].text == "{"
            marker = k + (3 if braced else 1)
            if marker < len(row) and row[marker].text in ("=", ":="):
                body = row[marker+1:]
                raw = src.text[body[0].start:body[-1].end] if any(t.end in ends for t in body) else None
                scope.append((indent, row[k+1 if braced else k].text, raw))
    return ends


def _cast(ty, value, negative):
    if negative:
        value = f"i64.from_bits({value})"
        if ty == "i64":
            return value
    return f"{ty}({value})"


def _fixed_encoding(expr, caller):
    # A family can construct different endpoints at the same source location.
    body = re.sub(r"word\s*\(|[()\s]", "", expr).removeprefix("-")
    head = r"0[xX][\da-fA-F_]+|\d[\d_]*|(?:[iu](?:8|16|32|64)|word)\.(?:min|max)"
    return body.split(".")[0] not in caller and re.fullmatch(rf"(?:{head})(?:\.bits)+", body)


def rewrite(src):
    _shared_results(src)
    for pos, name in sorted(set(src.trace("word_constructor"))):
        # An imported template can spell a built-in literally or receive
        # it as syntax. Only the latter sees the caller's constructor.
        line = src.position(pos)[0]
        if name in src.bindings["used"] or any(
                owner == str(src.path) and row == line and name in bindings.values()
                for rows in src.origins.values() for owner, row, _, _, bindings in rows):
            src.review(pos, f"The draft used the built-in {name}. Rename the type or its import to keep that operation.")
    casts = {}
    offsets = {}
    events = src.trace("numbers")
    raw = _raw_literals(src) if events else {}
    needed = {start for start, (_, (reason, _)) in events if reason == "value"}
    negative = set()
    for start, (ty, (reason, last)) in events:
        # A signed peer matters only if another instance needs a conversion.
        if reason == "peer" and start not in needed:
            continue
        if reason == "choice":
            # Draft layout turned inline choices into two separate assignments.
            before = src.text[src.text.rfind("\n", 0, start) + 1:start]
            if not re.search(r"=>?\s*if\b.*\b(?:then|else)\s*$", before):
                continue
        if last is None:
            if reason not in ("literal", "negated", "offset"):
                src.review(start, f"insert an explicit {ty} conversion in the generated expression")
            continue
        filename, (line, col) = last
        source = src.files.get(Path(filename), src)
        origins = source.origins.get(source.locate(filename))
        caller = origins[line - 1][4] if origins else {}
        file, line, col = source.authored(filename, line, col)
        if reason in ("literal", "negated", "offset") and (file != src.path or src.offset(line, col) not in raw):
            continue
        if file != src.path or src.offset(line, col) <= start:
            src.review(start, f"locate the operand that needs conversion to {ty} before expansion")
            continue
        span = start, src.offset(line, col)
        if reason == "offset":
            expr = raw[span[1]] or src.text[start:span[1]]
            offsets.setdefault(span, set()).add(ty if _fixed_encoding(expr, caller) else None)
            continue
        if reason == "digit":
            text = src.text[start:span[1]].strip("() \t\r\n")
            spelling = "true" if ty == "1" else "false"
            if text.removeprefix("-").strip("() \t\r\n") == spelling:
                # Unary minus checked the subtraction in the receiving type.
                src.replace(*span, f"(0 - {ty})" if text.startswith("-") else ty)
            else:
                src.review(start, f"write the numeric operand {ty} before expansion")
            continue
        if reason == "negated":
            negative.add(span)
        suffix = ".from_bits" if reason == "representation" else ""
        aliases = {key + suffix for key, value in caller.items() if value == ty}
        if reason == "literal":
            # A conversion may itself have supplied the observed slot.
            prefix = src.text[src.text.rfind("\n", 0, start) + 1:start]
            ctor = re.search(r"([\w.]+)\s*\(\s*$", prefix)
            if ctor and ctor[1] in aliases | {ty} and src.text[span[1]:].lstrip().startswith(")"):
                continue
        types, common = casts.setdefault((span, reason == "shift"), (set(), aliases))
        types.add(ty + suffix)
        common.intersection_update(aliases)

    for span, values in offsets.items():
        casts.pop((span, False), None)
        if len(values) == 1 and None not in values:
            src.replace(*span, values.pop())
        else:
            src.review(span[0], "pass an integer literal for this numeric offset in each expansion")

    for ((start, end), shift), (types, aliases) in casts.items():
        # A bare shift with a word count needs no draft cast. Its narrower
        # instances must use the template parameter even if all report u32.
        if len(aliases) == 1 and types != {"word"}:
            ty, = aliases
        elif len(types) == 1:
            ty, = types
        else:
            src.review(start, "use a type parameter for " + ", ".join(sorted(types)))
            continue
        negated = (start, end) in negative
        if negated:
            # The positive magnitude of a signed minimum does not fit its type.
            minus = re.match(r"[\s(]*-", src.text[start:end])
            if not minus:
                src.review(start, "spell the negation of this raw encoding before expansion")
                continue
            pos = start + minus.end() - 1
            src.replace(pos, pos + 1, "0 -% ")
        # A surrounding conversion consumes the shift at its original width.
        src.replace(start, end, lambda render, a=start, b=end, t=ty, neg=negated: _cast(t, render(a, b), neg),
                    order=int(shift))
