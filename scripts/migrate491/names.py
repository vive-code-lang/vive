"""Preserve places and qualified calls that hid reserved spellings."""
from bisect import bisect_left
from pathlib import Path

from .edits import fresh


def private_workers(src, local, closures):
    """Keep each type name and move competing private workers to fresh names."""
    types = set(src.bindings["typeHeads"]) | set(src.bindings["numeric"])
    # An expansion in another file can select a case hidden by a private
    # worker where the expression was written.
    types.update(name for _, ((path, _), (name, builtin)) in src.trace("value_ops")
                 if builtin and src.locate(path) != str(src.path))
    workers = {(p["sourceName"], False) for p in src.procedures if p["private"] and
               p["origin"] == str(src.path) and p["sourceName"] in types}
    types.update(src.private_types)
    types.update(n for p in src.signatures if p["scope"] == "local" for n in p["type_params"])
    workers.update((name, True) for name in closures if name in types)
    if not workers:
        return {}
    used = {t.text.strip("`") for t in src.tokens} | local | {p["sourceName"] for p in src.procedures}
    renamed = {key: fresh(used, key[0] + "_fn") for key in sorted(workers)}
    local.update(renamed.values())
    return renamed


QUOTED = {"true", "false", "if", "match", "spawn", "await"}


def quote_place(name):
    return f"`{name}`" if name in QUOTED or "-" in name else name


def _quote_actual(src, token, uses, name):
    """Follow the index through nested template arguments to its written supplier."""
    for (path, line), bindings in uses:
        if dict(bindings).get(token.text) != name:
            break
        src = src.files[Path(path)]
        args = dict(dict(src.trace("template_actuals")).get(line, ()))
        column, default = args.get(token.text, (None, None))
        if column is None:
            # Captured defaults are supplied explicitly at this use.
            return default == name
        at = src.offset(line, column)
        token = next(t for t in src.tokens if t.start == at)
    if token.text != name:
        return False
    src.replace(token.start, token.end, quote_place(name))
    return True


def _selected_index(src, offset):
    """Parts of a selected path share the position of the column in the body."""
    reads = [(site, k) for pos, (site, k) in src.trace("member_shadows") if pos == offset and k in QUOTED]
    tokens = src.tokens
    i = next((i for i, t in enumerate(tokens) if t.start == offset), None)
    if not reads or i is None:
        return False
    key = tokens[i + int(tokens[i].text == "{")].text
    for form in reversed(src.column_inputs):
        columns = [k.strip("{}") for k in form["fields"]]
        if not form["first"] <= i < form["stop"] or key not in columns:
            continue
        field = columns.index(key)
        cells = (row[field] for row in form["cells"])
        indices = [tokens[j] for a, b in cells for j in range(a + 1, b)
                   if tokens[j - 1].text == "[" and tokens[j + 1].text == "]"]
        for site, name in reads:
            uses = src.invocations.get(site, ())
            bindings = dict(uses[0][1]) if uses else {}
            targets = [t for t in indices if bindings.get(t.text, t.text) == name]
            if not targets or not all(_quote_actual(src, t, uses, name) for t in targets):
                return False
        return True
    return False


def storage_parts(src, labels=False):
    """Find the tokens for a literal selector or bound place in a draft operand."""
    tokens = src.tokens
    for offset, key in sorted(set(src.trace("storage_labels" if labels else "storage_places"))):
        i = bisect_left(tokens, offset, key=lambda t: t.start)
        if tokens[i].text == f"`{key}`":
            yield key, tokens[i:i + 1]
            continue
        for name in key.split("."):
            first = i
            word = ""
            while i < len(tokens) and len(word) < len(name):
                word += tokens[i].text.strip("`")
                i += 1
            if word != name:
                if not labels:
                    src.review(offset, f"quote the generated storage place {key} with backticks")
                break
            if labels or "-" in name or name in QUOTED:
                yield name, tokens[first:i]
            i += 1  # member separator


def rewrite(src):
    sites = set(map(tuple, src.trace("names")))
    for name, tokens in storage_parts(src):
        if tokens[0].text == f"`{name}`":
            if "." in name and tokens[0].line in src.template_lines:
                # Leave the receiver visible to fragment substitution.
                path = ".".join(map(quote_place, name.split(".")))
                src.replace(tokens[0].start, tokens[0].end, path)
            continue
        if name in QUOTED:
            sites.add((tokens[0].start, True))
        else:
            src.replace(tokens[0].start, tokens[-1].end, quote_place(name))
    sites.update((src.offset(*at), bound) for at, bound in src.trace("names_raw"))
    if not sites and not src.exposed_inputs:
        return
    names = {t.start: t for t in src.tokens if t.text in QUOTED}
    # A shared declaration must spell its new syntax input the same way.
    for offset, (_, (_, key)) in src.trace("frame_local"):
        token = names.get(offset)
        if token and token.text == key and (src.template_lines.get(token.line), key) in src.exposed_inputs:
            sites.add((offset, True))
    for offset, bound in sorted(sites):
        if not bound:
            continue
        if (offset, False) in sites:
            src.review(offset, "the same token names a place and a keyword across expansions")
        elif token := names.get(offset):
            src.replace(offset, token.end, quote_place(token.text))
        elif not _selected_index(src, offset):
            src.review(offset, "quote the generated place name with backticks")
