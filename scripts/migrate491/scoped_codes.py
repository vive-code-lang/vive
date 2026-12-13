"""Keep the owners selected by draft file and procedure defaults."""
from collections import defaultdict


def rewrite(src):
    # Join split selectors, keeping the label in `arg: ::Member`.
    tokens = src.tokens
    joined, prefixes_at = set(), {}
    for i in range(len(tokens) - 2):
        a, b = tokens[i], tokens[i + 1]
        if a.text == b.text == ":" and a.end < b.start and tokens[i + 2].text != ":":
            joined.add(a.start)
            gap = src.text[a.end:b.start]
            src.replace(a.start, b.end, "::" + (gap if "\n" in gap else gap.rstrip()))

    headers = src.trace("code_headers")
    prefixes = src.trace("member_prefixes")
    bare = src.trace("bare_members")
    if not headers and not prefixes and not bare and not joined:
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
    shadows = set(src.trace("member_shadows"))
    for start, (family, key) in bare:
        if (start, key) in shadows:
            src.review(start, f"Some calls read the place {key} and others select {family}::{key}. "
                       f"Pass the expression that reads {key} explicitly.")
        if start in indices and key != tokens[indices[start]].text:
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
        prefixes_at[start] = family + ("::" if full else "")
        if full:
            lines.add(t.line)
            if start in dynamic and t.text.isidentifier():
                src.replace(start, t.end, "{" + t.text + "}")
        src.replace(start, start, prefixes_at[start])
    # A lexical override can also require an explicit copy of this default.
    # Apply the same edits at the draft's token offsets in its normalized text.
    for line, (key, (raw, sites)) in src.trace("template_default"):
        value = raw
        for col, off in sorted(sites, key=lambda p: p[1], reverse=True):
            pos = src.offset(line, col)
            if pos in joined and value[off:off+3] == ": :":
                value = value[:off] + "::" + value[off+3:]
            if pos in prefixes_at:
                value = value[:off] + prefixes_at[pos] + value[off:]
        if value != raw:
            src.qualified_defaults.setdefault(line, {})[key, raw] = value
    # An individually qualified member needs commas in a flat set.
    for start in commas:
        i = indices.get(start)
        if i and tokens[i].line in lines:
            end = tokens[i - 1].end
            src.replace(end, end, ",")
    src.bindings["used"] = sorted(used)
