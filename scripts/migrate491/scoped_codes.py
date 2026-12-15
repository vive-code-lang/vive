"""Keep the owners selected by draft file and procedure defaults."""
from collections import Counter, defaultdict

from .edits import all_spellings, fresh


def rewrite(files):
    member_rows = {site for src in files.values() for _, (site, _) in src.trace("bare_members")}
    taken = all_spellings(files.values())
    for src in files.values():
        _rewrite(src, member_rows, taken)


def _rewrite(src, member_rows, taken):
    # Join split selectors, keeping the label in `arg: ::Member`.
    tokens = src.tokens
    joined, prefixes_at = set(), {}
    src.split_selectors = joined
    compact = {tuple(at) for at in src.trace("template_join")}
    for i in range(len(tokens) - 2):
        a, b = tokens[i], tokens[i + 1]
        if a.text != ":" or b.text != ":":
            continue
        # A selector names literal members, even when another operand
        # reads a place with the same spelling.
        j = i + 2
        if tokens[j].text == "[":
            while tokens[j].text != "]":
                src.member_labels.add(tokens[j].start)
                j += 1
        else:
            src.member_labels.add(tokens[j].start)
        if a.end < b.start and tokens[i + 2].text != ":":
            joined.add(a.start)
            if (b.line, b.column) in compact:
                continue  # The template operand reader joins the entire name.
            gap = src.text[a.end:b.start]
            src.replace(a.start, b.end, "::" + (gap if "\n" in gap else gap.rstrip()))

    headers = src.trace("code_headers")
    prefixes = src.trace("member_prefixes")
    bare = src.trace("bare_members")
    if not headers and not prefixes and not bare and not joined and not src.selector_marks:
        return
    indices = src.token_index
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
    selected = defaultdict(lambda: defaultdict(set))
    for start, (site, family) in prefixes:
        if family == ",":
            if site in member_rows:
                commas.add(start)
        else:
            selected[start, None][family].add(site)
    for start, (site, (family, key)) in bare:
        selected[start, key][family].add(site)
        if start in indices and key != tokens[indices[start]].text:
            dynamic.add(start)
    for start, (site, key) in src.trace("member_shadows"):
        if (start, key) in selected:
            selected[start, key][None].add(site)
    replacements = dict(src.selector_marks)
    used = set(src.bindings["used"])
    # Prefer one visible family for both a default and the body that uses
    # it, even when some callers supplied the default explicitly.
    counts = Counter((key, owner) for (_, key), uses in selected.items() for owner in uses)
    aliases = {}
    for (start, key), uses in selected.items():
        if len(uses) == 1:
            names[start].add((next(iter(uses)), key is not None))
            continue
        families = uses.keys() - {None}
        preferred = min(families, key=lambda f: (f not in src.bindings["syntax"],
                                                 -counts[key, f], -len(uses[f]), f))
        suffix = "::" + key if key else ""
        value = preferred + suffix
        calls = {site: owner + suffix if owner else key for owner, sites in uses.items()
                 for site in sites}
        if start in dynamic or not calls.keys() <= src.invocations.keys():
            src.review(start, "pass the selected code member explicitly at each expansion")
            continue
        if value not in aliases:
            aliases[value] = fresh(taken, key + "_value" if key else "Codes")
        name = aliases[value]
        width = len(key or "")
        src.replace(start, start + width, name)
        replacements[start] = width, name
        src.member_labels.add(start)
        src.member_defaults[start] = name, value, calls
        used.update(families)
    for start, owners in names.items():
        if len(owners) != 1 or start not in indices:
            src.review(start, "qualify this code member in each expansion")
            continue
        family, full = next(iter(owners))
        used.add(family)
        t = tokens[indices[start]]
        prefixes_at[start] = family + ("::" if full else "")
        if full and start in dynamic and t.text.isidentifier():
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
            if pos in replacements:
                size, role = replacements[pos]
                value = value[:off] + role + value[off + size:]
        if value != raw:
            src.qualified_defaults.setdefault(line, {})[key, raw] = value
    # An individually qualified member needs commas in a flat set.
    for start in commas:
        i = indices.get(start)
        if i:
            end = tokens[i - 1].end
            src.replace(end, end, ",")
    src.bindings["used"] = sorted(used)
