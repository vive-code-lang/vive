"""Keep the owners selected by draft file and procedure defaults."""
from collections import defaultdict

from .templates import defaults


def rewrite(src):
    # Join split selectors, keeping the label in `arg: ::Member`.
    tokens = src.tokens
    for i in range(len(tokens) - 2):
        a, b = tokens[i], tokens[i + 1]
        if a.text == b.text == ":" and a.end < b.start and tokens[i + 2].text != ":":
            gap = src.text[a.end:b.start]
            src.replace(a.start, b.end, "::" + (gap if "\n" in gap else gap.rstrip()))

    headers = src.trace("code_headers")
    prefixes = src.trace("member_prefixes")
    bare = src.trace("bare_members")
    if not headers and not prefixes and not bare:
        return
    indices = {t.start: i for i, t in enumerate(tokens)}
    for start, _ in headers:
        i = indices[start]
        j = i + 1
        while j < len(tokens) and tokens[j].line == tokens[i].line:
            j += 1
        last = tokens[j - 1].end
        end = src.text.find("\n", last) + 1 or len(src.text)
        tail = src.text[last:end]
        if tail.strip():
            src.replace(start, end - len(tail.lstrip()), "")
        else:
            src.replace(src.offset(tokens[i].line), end, "")

    names = defaultdict(set)
    dynamic = set()
    commas = set()
    for start, family in prefixes:
        if family == ",":
            commas.add(start)
        else:
            names[start].add((family, False))
    fallbacks = {}
    for start, (family, key) in bare:
        if start in indices:
            i = indices[start]
            if i not in fallbacks:
                fallbacks[i] = {t.text: t.start for t in defaults(tokens, i, tokens[i].text)}
            if key in fallbacks[i]:
                start = fallbacks[i][key]
                line = tokens[indices[start]].line
                src.qualified_defaults.setdefault(line, {})[tokens[i].text, key] = family + "::" + key
            elif key != tokens[i].text:
                dynamic.add(start)
        names[start].add((family, True))

    used = set(src.bindings["used"])
    lines = set()
    for start, owners in names.items():
        if len(owners) != 1 or start not in indices:
            src.review(start, "qualify this code member in each expansion")
            continue
        family, full = next(iter(owners))
        used.add(family)
        t = tokens[indices[start]]
        if full:
            lines.add(t.line)
            if start in dynamic and t.text.isidentifier():
                src.replace(start, t.end, "{" + t.text + "}")
            src.replace(start, start, family + "::")
        else:
            src.replace(start, start, family)
    # An individually qualified member needs commas in a flat set.
    for start in commas:
        i = indices.get(start)
        if i and tokens[i].line in lines:
            end = tokens[i - 1].end
            src.replace(end, end, ",")
    src.bindings["used"] = sorted(used)
