"""Preserve places and qualified calls that hid reserved spellings."""
from collections import defaultdict
from functools import cache
from itertools import chain
from pathlib import Path
import re

from .columns import rewrite_cells
from .edits import fresh
from .templates import NAME


def type_names(ty):
    return re.findall(r"[A-Za-z_][\w.]*", ty.partition("@")[0])


def private_workers(src, local, closures, conflicts):
    """Move private workers that conflict with a type or a generated callback."""
    types = set(src.bindings["typeHeads"]) | set(src.bindings["numeric"])
    # An expansion in another file can select a case hidden by a private
    # worker where the expression was written.
    types.update(name for _, ((path, _), (name, builtin)) in src.trace("value_ops")
                 if builtin and src.locate(path) != str(src.path))
    blocked = types | conflicts
    workers = {(p["sourceName"], False) for p in src.procedures if p["private"] and
               p["origin"] == str(src.path) and p["sourceName"] in blocked}
    types.update(src.private_types, src.package_types)
    types.update(n for p in src.signatures if p["scope"] == "local" for n in p["type_params"])
    workers.update((name, True) for name in closures if name in types)
    if not workers:
        return {}
    used = src.unquoted_names() | local | src.namespace_labels
    used.update(p["sourceName"] for p in src.procedures)
    renamed = {key: fresh(used, key[0] + "_fn") for key in sorted(workers)}
    local.update(renamed.values())
    return renamed


def fresh_alias(src, stem, reserved=()):
    used = src.unquoted_names() | set(src.bindings["used"])
    return fresh(used.union(reserved), stem)


def receiver_roles(files, private, renamed):
    """Preserve each use of a type name as a place or a variant constructor."""
    environments = {(file, name, ty): target for src in files.values()
                    for _, ((file, _), (name, (ty, _))) in src.trace("worker_place")
                    if (target := private.get(files[Path(file)], {}).get((name, True)))}

    @cache
    def alias(file, name):
        if target := renamed.get((file, name)):
            return target
        caller = files[Path(file)]
        target = fresh_alias(caller, name + "_case")
        head = caller.bindings["typeHeads"][name]
        end = len(caller.text)
        caller.replace(end, end, f"\ntype {target}{head[len(name):]} = {head}\n")
        return target

    for src in files.values():
        choices, changed = defaultdict(list), set()
        for pos, (site, (name, (shadow, rows))) in src.trace("case_owner"):
            if not files[Path(site[0])].case_tags(name):
                continue
            target = alias(site[0], name) if shadow else name
            choices[pos].append((src, site, rows, target))
            if shadow:
                changed.add(pos)
        for pos, (site, (name, (ty, rows))) in src.trace("type_place"):
            target = environments.get((site[0], name, ty), name)
            choices[pos].append((src, site, rows, target))
            if target != name:
                changed.add(pos)
            if methods := src.receiver_targets.get(pos):
                tags = files[Path(site[0])].case_tags(name)
                if any(method in tags for method, _ in methods):
                    src.case_receivers[pos].update(tags)
                    changed.add(pos)
        if not changed:
            continue
        homes = {row[0].line: i for i, (_, _, body) in enumerate(src.declarations({"fragment", "family"}))
                 for row in body}
        # A name introduced inside a fragment remains local there unless
        # its declaration has already moved to a supplied input.
        locals_ = ((pos, name) for pos, (_, (_, name)) in src.trace("frame_local"))
        scoped = ((pos, name) for pos, (_, (_, (_, name))) in src.trace("scoped_place"))
        bound_here = {(homes.get(src.position(pos)[0]), name)
                      for pos, name in chain(locals_, scoped)
                      if (term := NAME.match(src.text, pos)) and term.span() not in src.bound_names}
        for pos in sorted(changed):
            uses = choices[pos]
            term = NAME.match(src.text, pos)
            lexical = (homes.get(src.position(pos)[0]), term[0].strip("`")) in bound_here
            uniform = len({value for *_, value in uses}) == 1
            if uniform and (lexical or not any(src.invocations.get(site) for _, site, _, _ in uses)):
                src.replace(*term.span(), uses[0][-1])
            else:
                src.bound_names[term.span()] = [("receiver", uses)]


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
        token = src.token_at(at)
    if token.text != name:
        return False
    src.replace(token.start, token.end, quote_place(name))
    return True


def _selected_index(src, offset):
    """Parts of a selected path share the position of the column in the body."""
    reads = [(site, k) for pos, (site, k) in src.trace("member_shadows") if pos == offset and k in QUOTED]
    tokens = src.tokens
    i = src.token_index.get(offset)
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
        i = src.index_at(offset)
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
    sites.update((at, True) for at, (_, key) in src.trace("place_write")
                 if key in QUOTED and (term := NAME.match(src.text, at)) and term[0] == key)
    if not sites and not src.exposed_inputs:
        return
    names = {t.start: t for t in src.tokens if t.text in QUOTED}
    # A shared declaration must spell its new syntax input the same way.
    for offset, (_, (_, key)) in src.trace("frame_local"):
        token = names.get(offset)
        if token and token.text == key and (src.template_lines.get(token.line), key) in src.exposed_inputs:
            sites.add((offset, True))
    generated = []
    for offset, bound in sorted(sites):
        if not bound:
            continue
        if (offset, False) in sites:
            src.review(offset, "the same token names a place and a keyword across expansions")
        elif token := names.get(offset):
            src.replace(offset, token.end, quote_place(token.text))
        elif not _selected_index(src, offset):
            generated.append(offset)
    if generated:
        quoted = rewrite_cells(src, generated, "place", lambda k, _: quote_place(k) if k in QUOTED else k)
        for offset in sorted(set(generated) - quoted):
            src.review(offset, "quote the generated place name with backticks")
