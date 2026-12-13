"""Preserve places and qualified calls that hid reserved spellings."""
from collections import defaultdict


def _numeric(src):
    targets = defaultdict(set)
    for offset, call in src.trace("numeric_names"):
        targets[offset].add(tuple(call))
    written = {t.start: t for t in src.tokens if t.start in targets}
    for offset, calls in sorted(targets.items()):
        if not any(target for _, target in calls):
            continue
        if len(calls) != 1:
            src.review(offset, "numeric name resolves differently across expansions")
            continue
        name, target = next(iter(calls))
        if name == target:
            src.review(offset, f"rename the callable {name} to preserve the primitive conversion")
        elif (token := written.get(offset)) and token.text == name:
            src.replace(offset, token.end, target)
        else:
            src.review(offset, f"qualify the generated call as {target}")


def rewrite(src):
    _numeric(src)
    sites = set(map(tuple, src.trace("names")))
    if not sites:
        return
    words = {"true", "false", "if", "match", "spawn", "await"}
    names = {t.start: t for t in src.tokens if t.text in words}
    for offset, bound in sorted(sites):
        if not bound:
            continue
        if (offset, False) in sites:
            src.review(offset, "the same token names a place and a keyword across expansions")
        elif token := names.get(offset):
            src.replace(offset, token.end, f"`{token.text}`")
        else:
            src.review(offset, "quote the generated place name with backticks")
