"""Separate declaration instantiation, place types and arithmetic policies."""
from itertools import groupby
from operator import attrgetter


def rewrite(src):
    modes = {line: (col, mode, ty) for line, col, mode, ty in src.trace("policies")}
    for line, tokens in groupby(src.tokens, attrgetter("line")):
        head = next(tokens)
        if head.text != "defaults":
            continue
        tail = list(tokens)
        if len(tail) < 2:
            continue
        indent = " " * (head.column - 1)
        after = ""
        if tail[0].text == "..":
            if line not in modes:
                src.review(head.start, "Cannot resolve the arithmetic mode of this family")
                continue
            col, mode, ty = modes[line]
            if ty:
                after = f"\n{indent}places: {ty}"
            src.replace(head.start, head.end, "instantiate")
            src.replace(tail[0].start, tail[0].end, "")
            if not col:
                end = tail[-1].end
                src.replace(end, end, f"{after}\n{indent}arithmetic {mode}")
                continue
            start = src.offset(line, col)
        else:
            policy = tail[-2] if tail[-1].text == "ambient" else tail[-1]
            if policy.text not in {"checked", "wrapping"} or not tail[0].text.isidentifier():
                continue
            src.replace(head.start, head.end, "places:")
            start = policy.start
        gap = start
        while src.text[gap-1] in " \t":
            gap -= 1
        src.replace(gap, start, f"{after}\n{indent}arithmetic ")
