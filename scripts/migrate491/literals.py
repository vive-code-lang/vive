"""Distinguish literal spellings from places and retain exact byte escapes."""
from collections import Counter, defaultdict
import re


def _boolean_places(src):
    evidence = defaultdict(set)
    for p in src.procedures:
        names = {"true", "false"}.intersection(t["name"] for t in p["args"])
        if not names:
            continue
        uses = Counter((p["location"], n) for n in names)
        uses.update((op["location"], n) for op in p["body"] for n in op["words"] if n in names)
        for site, count in uses.items():
            evidence[site].add(count)
    if not evidence:
        return
    written = defaultdict(list)
    for t in src.tokens:
        if t.text in ("true", "false"):
            written[(f"{src.path}:{t.line}", t.text)].append(t)
    for site in written.keys() & evidence.keys():
        tokens = written[site]
        if evidence[site] != {len(tokens)}:
            src.review(tokens[0].start, "quote the place uses of " + site[1] + " with backticks")
            continue
        for t in tokens:
            src.replace(t.start, t.end, f"`{t.text}`")


def rewrite(src):
    _boolean_places(src)
    for i, token in enumerate(src.tokens):
        if not token.text.startswith('"') or r'\x' not in token.text:
            continue
        if i and src.tokens[i - 1].end == token.start and src.tokens[i - 1].text == 'be':
            continue
        if 'x' in re.findall(r'\\(.)', token.text):
            src.replace(token.start, token.end, 'b' + token.text)
