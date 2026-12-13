"""Preserve places and qualified calls that hid reserved spellings."""
from collections import defaultdict

from .values import fresh


def _private(src):
    declarations = {(p["location"], p["sourceName"]) for p in src.procedures if p["private"] and p["numeric"]}
    if not declarations:
        return {}
    headers = {offset for offset, _ in src.trace("signatures")}
    used = {t.text for t in src.tokens} | {p["sourceName"] for p in src.procedures}
    renamed = {}
    for token in src.tokens:
        if token.start in headers and (f"{src.path}:{token.line}", token.text) in declarations:
            renamed[token.text] = fresh(used, token.text + "_fn")
            src.replace(token.start, token.end, renamed[token.text])
    return renamed


def _numeric(src):
    renamed = _private(src)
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
        target = renamed.get(target, target)
        if name == target:
            src.review(offset, f"rename the callable {name} to preserve the primitive conversion")
        elif (token := written.get(offset)) and token.text == name:
            src.replace(offset, token.end, target)
        else:
            src.review(offset, f"qualify the generated call as {target}")


QUOTED = {"true", "false", "if", "match", "spawn", "await"}


def quote_place(name):
    return f"`{name}`" if name in QUOTED else name


def rewrite(src):
    _numeric(src)
    sites = set(map(tuple, src.trace("names")))
    if not sites:
        return
    names = {t.start: t for t in src.tokens if t.text in QUOTED}
    for offset, bound in sorted(sites):
        if not bound:
            continue
        if (offset, False) in sites:
            src.review(offset, "the same token names a place and a keyword across expansions")
        elif token := names.get(offset):
            src.replace(offset, token.end, quote_place(token.text))
        else:
            src.review(offset, "quote the generated place name with backticks")
