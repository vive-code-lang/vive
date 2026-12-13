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
        file, line, col = source.authored(filename, line, col)
        if file != src.path or src.offset(line, col) <= start:
            src.review(start, f"locate the operand that needs conversion to {ty} before expansion")
            continue
        span = start, src.offset(line, col)
        if casts.setdefault(span, ty) != ty:
            src.review(start, f"expanded operands need distinct conversions to {casts[span]} and {ty}")

    for (start, end), ty in casts.items():
        src.replace(start, end, lambda render, a=start, b=end, t=ty: f"{t}({render(a, b)})")
