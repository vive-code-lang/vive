"""Retain draft arithmetic widths with explicit conversions at the original use."""
from pathlib import Path
import re


def rewrite(src):
    casts = {}
    for start, (ty, (branch, last)) in src.trace("numbers"):
        if branch:
            # Draft layout turned inline choices into two separate assignments.
            before = src.text[src.text.rfind("\n", 0, start) + 1:start]
            if not re.search(r"=>?\s*if\b.*\b(?:then|else)\s*$", before):
                continue
        if last is None:
            src.review(start, f"insert an explicit {ty} conversion in the generated expression")
            continue
        filename, (line, col) = last
        source = src.files.get(Path(filename), src)
        origins = source.origins.get(source.locate(filename))
        caller = origins[line - 1][4] if origins else {}
        file, line, col = source.authored(filename, line, col)
        if file != src.path or src.offset(line, col) <= start:
            src.review(start, f"locate the operand that needs conversion to {ty} before expansion")
            continue
        span = start, src.offset(line, col)
        aliases = {key for key, value in caller.items() if value == ty}
        types, common = casts.setdefault(span, (set(), aliases))
        types.add(ty)
        common.intersection_update(aliases)

    for (start, end), (types, aliases) in casts.items():
        # A bare shift with a word count needs no draft cast. Its narrower
        # instances must use the template parameter even if all report u32.
        if len(aliases) == 1 and types != {"word"}:
            ty, = aliases
        elif len(types) == 1:
            ty, = types
        else:
            src.review(start, "use a type parameter for " + ", ".join(sorted(types)))
            continue
        src.replace(start, end, lambda render, a=start, b=end, t=ty: f"{t}({render(a, b)})")
