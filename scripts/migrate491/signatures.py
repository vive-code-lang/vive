"""Spell draft input and result types and slot mappings where the header selected them."""
from collections import defaultdict
from dataclasses import dataclass
from functools import cache
from itertools import groupby
import re

from .draft import Token
from .numbers import instance_arguments, observed_instance, shared_value

PHYSICAL = {"proc": "proc", "raw_method": "method", "map": "map"}


@dataclass(frozen=True)
class Selection:
    arguments: int | None
    marker: int | None
    anonymous: str | None
    commas: frozenset[int]
    physical: bool


@dataclass
class Header:
    kind: str
    name: str
    public: bool
    physical: bool
    tokens: list[Token]
    body: list[Token]
    selections: set[Selection]

    @property
    def start(self):
        return self.tokens[0].start

    @property
    def end(self):
        return self.tokens[-1].end

    @property
    def typed_result(self):
        return any(t.text == ")" and u.text == ":" for t, u in zip(self.tokens, self.tokens[1:]))


def _selections(src):
    by_name = defaultdict(set)
    for start, (file, line, args, marker, ty, commas, physical) in src.trace("signatures"):
        def offset(col):
            if col:
                _, row, pos = src.authored(file, line, col)
                return src.offset(row, pos)
        by_name[start].add(Selection(offset(args), offset(marker), ty,
                                     frozenset(map(offset, commas)), physical))
    return by_name


def declaration_name(tokens, i):
    stop = i + 1
    while (stop < len(tokens) and tokens[stop - 1].end == tokens[stop].start
           and tokens[stop].text not in ("<", ":", "(", "[", "->", "!", "=", "=>")):
        stop += 1
    return "".join(t.text for t in tokens[i:stop])


def _unexpanded(row, index, name):
    # An uninstantiated family has no trace. The explicit forms
    # -> :Type and -> place:Type are independent of the caller's scope.
    arrow = next((i for i, t in enumerate(row) if t.text == "->"), None)
    if arrow is None or arrow + 2 >= len(row):
        return set()
    anonymous = row[arrow + 1].text == ":"
    if not anonymous and row[arrow + 2].text != ":":
        return set()
    args = next(t for t in row if t.start >= row[index].start + len(name))
    if anonymous and args.text in ("<", "[", "cold", "open"):
        return set()
    marker = next((t.start for t in row[arrow + 2:] if t.text in ("=", "=>")), None)
    return {Selection(args.start, marker, "" if anonymous else None, frozenset(),
                      any(t.text == "?" for t in row[:arrow]))}


def input_groups(src):
    """Preserve contextual role names and the slots reached by a draft mode."""
    joins = dict(src.trace("slot_join"))
    if not joins:
        return
    for i, t in enumerate(src.tokens):
        text = joins.get(t.start)
        if text is None:
            continue
        start, end = t.start, t.end
        if text.startswith(":"):
            next_ = src.tokens[i + 1]
            start = end = next_.end if next_.text == "?" else t.end
        elif text == " ":
            while src.text[end:end + 1].isspace():
                end += 1
        src.replace(start, end, text)


def headers(src):
    """Return authored declarations, including generated rows only once."""
    if src.braced:
        return []
    choices = _selections(src)
    result = []
    in_interface = False
    for _, group in groupby(src.tokens, key=lambda t: t.line):
        row = list(group)
        first = row[0].text
        intro = int(first in ("pub", "policy", "private"))
        if intro >= len(row):
            continue
        kind = row[intro].text
        if row[0].column == 1:
            in_interface = kind in ("interface", "dynamic")
        seen = next((i for i, t in enumerate(row) if t.start in choices), None)
        if kind == "method" and not in_interface:
            i, kind = intro + 1, "raw_method"
        elif kind == "map" and intro + 4 < len(row):
            # Inside a procedure, map can also name an ordinary local.
            site = f"{src.path}:{row[0].line}"
            if row[0].column > 1 and not any(p["location"] == site for p in src.procedures):
                continue
            i = intro + 1
        elif kind in ("fn", "proc", "signature"):
            if (intro + 1 >= len(row) or row[intro + 1].text == ":"
                    or kind == "signature" and [t.text for t in row[1:3]] == ["edit", ":"]):
                continue
            i = intro + 1
            if in_interface:
                kind = "method"
        elif seen is None:
            continue
        elif kind in ("asm", "extern"):
            i = seen
        elif first == "private" and seen == 1:
            i, kind = 1, "fn"
        elif in_interface:
            i, kind = seen, "method"
        elif row[seen].text == "fn":
            i, kind = seen, "local"
        else:
            continue
        # The draft can also read a partially expanded copy of a declaration.
        # Its body must land on an actual marker in the authored row.
        sites = {t.start for t in row if t.text in ("=", "=>")}
        selected = {s for s in choices.get(row[i].start, ())
                    if s.marker is None or s.marker in sites}
        name = declaration_name(row, i)
        if not selected and kind in ("fn", "signature"):
            selected = _unexpanded(row, i, name)
        markers = {s.marker for s in selected if s.marker is not None}
        if len(markers) > 1:
            src.review(row[i].start, "expansions disagree about the start of the body")
            continue
        stop = next((j for j, t in enumerate(row)
                     if t.start in markers or t.text == "=>"), len(row))
        if kind == "extern":
            stop = next((j for j in reversed(range(len(row))) if row[j].text == "="), stop)
        public = first == "pub" or (first != "private" and (kind == "fn" or kind in PHYSICAL))
        physical = kind in PHYSICAL or any(s.physical for s in selected)
        result.append(Header(kind, name, public, physical, row[:stop],
                             row[stop:], selected))
    return result


def _visibility(src, h):
    tokens = h.tokens
    if h.kind != "fn" and h.kind not in PHYSICAL:
        return
    target = PHYSICAL.get(h.kind, "proc" if h.physical else "fn")
    first = tokens[0]
    if first.text == "private":
        if tokens[1].text != "fn" and tokens[1].text not in PHYSICAL.values():
            src.replace(first.start, first.end, target)
            return
        src.replace(first.start, tokens[1].start, "")
    elif first.text != "pub":
        src.replace(first.start, first.start, "pub ")
    kw = tokens[int(first.text in ("private", "pub", "policy"))]
    if kw.text != target:
        src.replace(kw.start, kw.end, target)


def _map(src, h):
    """Replace each bound layout with a static row selection, in draft order."""
    words = list(re.finditer(r"\S+", src.text[h.start:h.end]))
    name = 1 if words[0][0] == "map" else 2
    i = name + 1 + (words[name + 1][0] == "reverse")
    used = {t.text for t in h.tokens}
    layouts = {}
    target = words[name][0]
    rows = []
    indent = " " * (h.tokens[0].column - 1)
    for slot, arg in zip(("input", "output"), words[i:i + 2]):
        tag, separator, domain = arg[0].partition(":")
        if separator:
            while slot in used:
                slot += "_"
            label = slot + "_tag"
            while label in used:
                label += "_"
            layouts[tag] = slot
            target = target.replace("{" + tag + "}", "{" + label + "}")
            rows.append(f"static for {label} {slot} in {domain}")
        if tag in layouts:
            src.replace(h.start + arg.start(), h.start + arg.end(), layouts[tag])
    if rows:
        src.replace(h.start + words[name].start(), h.start + words[name].end(), target)
        loops = "".join(f"{row}\n{indent}{'  ' * depth}" for depth, row in enumerate(rows, 1))
        src.replace(h.start, h.start, loops, order=-1)


def _parentheses(src, h, stop):
    tokens = h.tokens
    starts = {s.arguments for s in h.selections}
    i = next((j for j, t in enumerate(tokens[:stop]) if t.start in starts), stop)
    if i == stop:
        src.replace(tokens[stop - 1].end, tokens[stop - 1].end, "()")
    elif tokens[i].text not in ("(", ":"):
        # Compact input groups can change modes without a comma. Preserve
        # the boundaries the draft inserted when we supply parentheses.
        commas = set().union(*(s.commas for s in h.selections))
        for j in range(i + 1, stop):
            if tokens[j].start in commas and tokens[j].text != ",":
                src.replace(tokens[j - 1].end, tokens[j - 1].end, ",")
        start, end = tokens[i].start, tokens[stop - 1].end
        left = tokens[i - 1].end
        if src.text[left:start].strip():
            left = start
        src.replace(left, end, lambda render: "(" + render(start, end) + ")")


def _vacancies(src, h):
    tokens = h.tokens
    starts = {s.arguments for s in h.selections}.union(*(s.commas for s in h.selections))
    ends = {":", ",", ")", "->", "!", "="}
    for i, marker in enumerate(tokens):
        if marker.text != "?" or (marker.start not in starts and tokens[i - 1].text not in ("(", ",")):
            continue
        src.replace(marker.start, marker.end, "")
        for j in range(i + 1, len(tokens)):
            name = tokens[j]
            if name.text in ends or name.start in starts:
                break
            # A generated name can span several adjacent tokens.
            if j + 1 < len(tokens) and name.end == tokens[j + 1].start and tokens[j + 1].text not in ends:
                continue
            src.replace(name.start, name.end, lambda render, n=name: render(n.start, n.end) + "?")


def _result(src, h, inherited=None):
    tokens = h.tokens
    types = {inherited} if inherited else {s.anonymous for s in h.selections}
    arrow = next((i for i, t in enumerate(tokens) if t.text == "->"), None)
    # A referenced signature supplies the opening on its own source row.
    local = any(s.arguments for s in h.selections)
    if h.physical and local and None in types:
        stop = next((i for i, t in enumerate(tokens) if t.text in ("->", "!")), len(tokens))
        _parentheses(src, h, stop)
    if arrow is not None:
        if len(tokens) == arrow + 1 or tokens[arrow + 1].text == "!":
            src.replace(tokens[arrow - 1].end, tokens[arrow].end, "")
        elif not types or (None in types and len(types) > 1):
            src.review(tokens[arrow].start, "no unique draft interpretation of this result")
        elif None not in types:
            if local:
                _parentheses(src, h, arrow)
            typed = arrow + 1 + int(tokens[arrow + 1].text == ":")
            src.replace(tokens[arrow - 1].end, tokens[typed].start, ":")
        else:
            for t in tokens[arrow + 1:]:
                if t.text == "?":
                    src.replace(t.start, t.end, "")
    if h.body and h.kind != "extern":
        marker = h.body[0]
        if len(h.body) == 1 or inherited:
            # A trailing => used the default result type for a statement body.
            if marker.text == "=>" and not types:
                src.review(marker.start, "include a caller that expands this implicit result")
                return
            if arrow is None and local and None not in types and not h.typed_result:
                if len(types) != 1:
                    src.review(marker.start, "expansions need different result types")
                    return
                _parentheses(src, h, len(tokens))
                src.replace(h.end, h.end, ":" + next(iter(types)))
            if len(h.body) == 1:
                src.replace(h.end, marker.end, "")
        elif marker.text == "=":
            if arrow is None and types == {None}:
                indent = " " * (tokens[0].column + 1)
                src.replace(h.end, h.body[1].start, "\n" + indent)
            else:
                src.replace(marker.start, marker.end, "=>")


def _annotations(src, tokens, inferred, shared):
    for i, first in enumerate(tokens):
        declared, used = shared.get(first.start, ((), ()))
        if used and used != declared:
            if len(used) != 1:
                src.review(first.start, f"callers disagree on the role group starting at '{first.text}'. "
                           "Give each layout its own signature")
                continue
            written, default, fields = next(iter(used))
            names = tokens[i:i + len(fields)]
            if [t.text for t in names] != [f[0] for f in fields] or any(f[3] for f in fields):
                src.review(first.start, "write the selected fields and types explicitly in this signature")
                continue
            roles = [(ty, mode) for _, ty, mode, _ in fields]
        elif first.start in inferred:
            holes, (written, default) = inferred[first.start]
            roles = [("word" if hole else "", written) for hole in holes]
        else:
            continue

        # An annotation overrides inherited modes. Repeat the permission
        # and default when a type or permission changes inside a group.
        j = i
        for (ty, mode), run in groupby(roles):
            if mode and mode != "out" and (j > i or not written):
                src.replace(tokens[j].start, tokens[j].start, mode + " ")
            j += len(list(run))
            last = tokens[j - 1]
            suffix = ":" + ty if ty else ""
            if j < i + len(roles):
                suffix += "," if default is None else f"={default},"
            if suffix:
                src.replace(last.start, last.end, lambda render, t=last, s=suffix: render(t.start, t.end) + s,
                            order=-1)


def _openings(src):
    uses = defaultdict(lambda: defaultdict(set))
    for pos, (site, last) in src.trace("all_fields"):
        end = None  # The draft selected a signature.
        if last:
            file, (row, col) = last
            _, row, col = src.authored(file, row, col)
            end = src.offset(row, col)
        uses[pos][end].add(site)

    requests = {}
    for pos, choices in uses.items():
        ends = choices.keys() - {None}
        if not ends:
            continue
        if len(ends) != 1 or src.text[pos:pos+2] != "..":
            src.review(pos, "separate record field openings from input signature splices in this template")
            continue
        end, = ends
        if None not in choices:
            src.replace(pos, end, lambda render, a=pos+2, b=end: render(a, b) + "(..)")
            continue
        name = src.text[pos + 2:end].lstrip()
        instances = defaultdict(set)
        for at, sites in choices.items():
            for file, line in sites:
                bindings, instance = observed_instance(src, file, line)
                label = re.sub(r"\{(\w+)\}", lambda m: bindings.get(m[1], m[0]), bindings.get(name, name))
                instances[instance].add(".." + label if at is None else label + "(..)")
        requests[pos, end - len(name), end] = pos, "pattern", instances
    for (pos, start, end), name in instance_arguments(src, requests).items():
        src.replace(pos, end, "{" + name + "}")
        src.input_patterns.add(start)


def _family_types(src, declarations):
    """Keep column, input and result types chosen at each family expansion."""
    if not src.template_lines and not src.column_types:
        return {}, {}

    families = {head for f in src.files.values()
                for _, (owner, (head, _)) in f.trace("family_use") if f.locate(owner) == str(src.path)}
    slots = {t.start: (h, i) for h in declarations if h.kind == "fn" and not h.physical
             and src.template_lines.get(h.tokens[0].line) in families
             for i, t in enumerate(h.tokens)}
    observations = defaultdict(set, sorted(src.column_types.items()))
    for pos, (file, line, _, _, ty, _, _) in src.trace("signatures"):
        if not ty or pos not in slots:
            continue
        h, _ = slots[pos]
        if (h.body and h.body[0].text == "=>" and not h.typed_result
                and not any(t.text in ("->", "!") for t in h.tokens)):
            observations[h.start].add((src.locate(file), line, ty))
    labels = {}
    for pos, (site, (used, _, _, roles)) in src.trace("shared_roles"):
        if not used and pos in slots:
            h, i = slots[pos]
            labels[pos] = h.tokens[i:i + len(roles)]
            for t, (_, ty, _, _) in zip(labels[pos], roles):
                observations[t.start].add((*site, ty))
    selected = _instance_choices(src, observations, "T")
    for end in src.column_types.keys() & selected.keys():
        src.replace(end, end, ":" + selected.pop(end))
    return selected, labels


def _instance_choices(src, observations, base):
    selected, requests = {}, {}
    for key, rows in observations.items():
        instances = defaultdict(set)
        for file, line, value in rows:
            _, instance = observed_instance(src, file, line)
            instances[instance].add(value)
        if (value := shared_value(src, instances)) is not None:
            selected[key] = value
        else:
            requests[key] = key, base, instances
    selected.update(instance_arguments(src, requests))
    return selected


def _layouts(src, declarations, inferred, shared):
    """Give each distinct set of roles a name, including nested input groups."""
    contracts = {h.tokens[0].line: h for h in declarations if h.kind == "signature"}
    roles = {line: [t.start for t in h.tokens if t.start in shared] for line, h in contracts.items()}
    conflicts = {p for positions in roles.values() for p in positions if len(shared[p][1]) > 1}
    if not conflicts:
        return

    # Expanded rows distinguish callers of the same authored template.
    callers = defaultdict(set)
    for pos, ((file, _), (row, mode, default, fields)) in src.trace("shared_roles"):
        if row:
            callers[(file, row), pos].add((mode, default, tuple(map(tuple, fields))))
    reads, targets = defaultdict(set), {}
    for pos, (caller, (file, name, site)) in src.trace("signature_read"):
        if site:
            owner, line, _ = src.authored(file, *site)
            if (owner == src.path and line in contracts and name == contracts[line].name
                    and src.text[pos:pos + len(name)] == name):
                root = src.locate(file), site[0]
                targets[root] = contracts[line]
                reads[caller].add((pos, root))
    baseline = {p: declared if p in conflicts else used for p, (declared, used) in shared.items()}
    names = {t.text for t in src.tokens}
    variants, pending = {}, set(callers)

    @cache
    def select(root, caller):
        h = targets[root]
        line = h.tokens[0].line
        slots = {}
        for pos in roles[line]:
            key = caller, pos
            slots[pos] = callers.get(key, baseline[pos])
            pending.discard(key)
        # A signature can itself use a different layout of an earlier group.
        children = [(pos, child, select(child, caller)) for pos, child in sorted(reads.get(root, ()))]
        if (all(values == baseline[p] for p, values in slots.items())
                and all(name == select(child, root) for _, child, name in children)):
            return h.name
        alt = src.variant()
        for pos, child, name in children:
            if name != targets[child].name:
                alt.replace(pos, pos + len(targets[child].name), name)
        _header(alt, h, inferred, {p: ((), values) for p, values in slots.items()})
        first = next(t for t in h.tokens if t.text == "signature")
        begin = src.text.index(h.name, first.end) + len(h.name)
        body = alt.apply((begin, h.end))
        if (line, body) not in variants:
            serial = 1
            while (name := h.name + str(serial)) in names:
                serial += 1
            names.add(name)
            variants[line, body] = name
            end = src.text.index("\n", h.end)
            indent = " " * (h.tokens[0].column - 1)
            src.replace(end, end, f"\n{indent}signature {name}{body}")
        return variants[line, body]

    # Render every variant against the original references before renaming them.
    choices, original = defaultdict(set), {}
    for caller, uses in sorted(reads.items()):
        for pos, root in sorted(uses):
            original[pos] = targets[root].name
            choices[pos].add((*caller, select(root, caller)))
    changes = {pos: rows for pos, rows in choices.items() if any(name != original[pos] for _, _, name in rows)}
    for pos, name in _instance_choices(src, changes, "Roles").items():
        src.replace(pos, pos + len(original[pos]), name)
    # Leave unmatched observations for the usual ambiguity diagnostic.
    for pos in conflicts - {p for _, p in pending}:
        shared[pos] = baseline[pos], baseline[pos]


def _header(src, h, inferred, shared, inherited=None):
    if inferred or shared:
        _annotations(src, h.tokens, inferred, shared)
    _visibility(src, h)
    if h.kind == "map":
        _map(src, h)
    elif h.kind not in PHYSICAL:
        if h.physical:
            _vacancies(src, h)
        _result(src, h, inherited)


def rewrite(src):
    _openings(src)
    groups = dict(src.trace("inferred_words"))
    declarations = headers(src)
    widths, labels = _family_types(src, declarations)
    observed = defaultdict(lambda: (set(), set()))
    for pos, ((file, row), (caller, mode, default, roles)) in src.trace("shared_roles"):
        used = caller is not None
        if not used and pos in widths:
            fields = []
            for label, (name, ty, access, opening) in zip(labels[pos], roles):
                if name != label.text and src.origins[file][row - 1][4].get(label.text) == name:
                    name = label.text
                    src.replace(label.start, label.end, "{" + name + "}")
                fields.append((name, widths.get(label.start, ty), access, opening))
            roles = fields
            used = True
        observed[pos][used].add((mode, default, tuple(map(tuple, roles))))
    _layouts(src, declarations, groups, observed)
    for h in declarations:
        inherited = widths.get(h.start)
        shared = observed if h.kind == "signature" or any(t.start in widths for t in h.tokens) else {}
        _header(src, h, groups, shared, inherited)
