"""Retain the schemas, workers and integer values selected by draft static rows."""
from collections import defaultdict
from pathlib import Path
from functools import cached_property
from itertools import pairwise
from typing import NamedTuple
import re

from .edits import fresh, indent, source_lines
from .products import TYPED, type_rows

DIGITS = {"true": "1", "false": "0"}


def _alias(src, name, kind):
    alias = (name if name.isidentifier() else "column") + "_" + kind
    while alias in src.text:
        alias += "_"
    return alias


def _target(value, names, use, raw):
    if not raw:
        return names.get((use, value), value)
    if (use, value + ".bits") in names:
        value = names[use, value + ".bits"]
    elif (use, value) in names:
        value = names[use, value]
    elif value in DIGITS:
        value = DIGITS[value]
    elif not value[0].isdigit():
        return value + ".bits"
    if value.startswith("-"):
        # Parentheses forced a signed operand before reading its word encoding.
        return f"word({(1 << 64) + int(value)})"
    return value


def _values(src, form, field):
    if form["rows"]:
        return [row[field] for row in form["rows"]]
    return [src.text[src.tokens[a].start:src.tokens[b].end] for a, b in (r[field] for r in form["cells"])]


def input_values(src, head, field):
    for form in src.column_inputs:
        if src.tokens[form["head"]] == head and field in form["fields"]:
            return form, _values(src, form, form["fields"].index(field))


def source_rows(src, form, bindings):
    """Keep the cells of each authored row together before a template is used."""
    from .templates import NAME, expand_name
    fields = form["fields"]
    if form["cells"] or form["rows"]:
        rows = zip(*(_values(src, form, i) for i in range(len(fields))))
    else:
        word = NAME.match(src.text, src.tokens[form["selector"]].start)
        if not word:
            return []
        rows = src.bindings["tables"].get(expand_name(word[0], bindings)[1], ())
    return [dict(zip(fields, row)) for row in rows if len(fields) == len(row)]


def add(src, form, name, values):
    """Append a column once, including the delimiters between ungrouped rows."""
    extra = form.setdefault("extra", {})
    for field, column in extra.items():
        if column == values:
            return field
    while name in extra:
        name += "_"
    tokens = src.tokens
    prev = tokens[form["selector"]-2]
    at = prev.start if prev.text == ")" else prev.end
    src.replace(at, at, (", " if prev.text == ")" else " ") + name, len(extra))
    extra[name] = values
    if rows := form["rows"]:
        for row, value in zip(rows, values):
            row.append(value)
        src.static_lists[tokens[form["selector"]].start] = rows
    elif len(extra) == 1:
        for i, row in enumerate(form["cells"]):
            last = row[-1][1]
            following = tokens[last+1].text
            prefix = ", " if following == ")" else " "
            comma = "" if following in (")", "]", ",") else ","
            src.replace(tokens[last].end, tokens[last].end,
                        lambda _, i=i, p=prefix, c=comma: "".join(p + col[i] for col in extra.values()) + c)
    return name


def _inline_catalog(src, form, role, names, reads):
    for i, field in enumerate(form["fields"]):
        cells = _values(src, form, i)
        selected = defaultdict(set)
        for name, env in reads:
            selected[env.get(field)].add(names[name])
        if all(len(selected[c]) == 1 for c in cells):
            return add(src, form, role, [next(iter(selected[c])) for c in cells])


class Catalogs:
    """Carry an owner in the selected row or choose it by name in the loop body."""

    def __init__(self, files, operands):
        self.files = files
        self.operands = operands
        self.loops = {}
        self.calls = {}

    @cached_property
    def taken(self):
        # The dispatch can copy a whole row, including quoted operands.
        return {w for src in self.files.values() for w in re.findall(r"\w+", src.text)}

    def reselect(self, src, form, field, values, call, targets):
        # Spell the selected symbol at the call so the receiving
        # fragment can resolve it against its own columns.
        resolved = tuple(targets.get(k, k) for k in values)
        if len(set(resolved)) == 1:
            return resolved[0]
        _, inputs = self.calls.setdefault((src, form["selector"], tuple(call)), (form, {}))
        key = field, resolved
        if key not in inputs:
            inputs[key] = fresh(self.taken, "catalog"), values
        return inputs[key][0]

    def select(self, src, form, pattern, names, reads=()):
        role = fresh(self.taken, "catalog")
        if form["cells"] and (owner := _inline_catalog(src, form, role, names, reads)):
            return owner
        prefix, brace, suffix = pattern.partition("{")
        match = pattern if brace else "{" + pattern + "}"
        if (brace and prefix and not any(prefix in env for _, env in reads)
                and all(n.startswith(prefix) and n[len(prefix):].isidentifier() for n in names)):
            match = brace + suffix
            names = {n[len(prefix):]: value for n, value in names.items()}
        _, groups = self.loops.setdefault((src, form["selector"]), (form, {}))
        roles = groups.setdefault((match, tuple(sorted(names))), {})
        for key, saved in roles.items():
            if saved == names:
                return key
        roles[role] = names
        return role

    def emit(self):
        books = {}
        for src, pos in sorted(self.loops, key=lambda site: site[1]):
            form, groups = self.loops[src, pos]
            for (match, labels), roles in groups.items():
                _dispatch(src, form, match, labels, roles, self.taken, books, len(groups) == 1)
        # At one call, resolve the outer row before any nested row
        # whose selected words may replace its operands.
        for src, index, call in sorted(self.calls, key=lambda key: -key[1]):
            form, inputs = self.calls[src, index, call]
            # Keep the operands of one row together. A single field
            # often distinguishes every combination needed by this call.
            rows = list(zip(*(values for _, values in inputs.values())))
            count = len(set(rows))
            patterns = [field if "{" in field else "{" + field + "}" for field, _ in inputs]
            for match, (_, labels) in zip(patterns, inputs.values()):
                if len(set(labels)) == count:
                    break
            else:
                # Join the selected names with a separator that keeps
                # distinct rows distinct, even when names contain '_'.
                separator = "_"
                while len(set(labels := [separator.join(row) for row in rows])) != count:
                    separator += "x"
                match = separator.join(patterns)
            roles = {key: dict(zip(labels, chosen)) for (_, chosen), (key, _) in inputs.items()}
            _dispatch(src, form, match, tuple(sorted(set(labels))), roles, self.taken, books, True, call)


def _dispatch(src, form, match, labels, roles, taken, books, single, call=()):
    header = src.tokens[form["selector"]]
    body = call or src.tokens[form["first"]:form["stop"]]
    first = next((t for t in body if t.line > header.line), None)
    if first is None:
        src.review(header.start, "Pass a catalog alongside each selected row")
        return
    enum = books.get((src, labels))
    if enum is None:
        enum = books[src, labels] = fresh(taken, "CatalogNames")
        start_line = src.template_lines.get(header.line) or next(
            t.line for t in reversed(src.tokens[:form["selector"]]) if t.column == 1)
        at = src.offset(start_line)
        src.replace(at, at, f"codes {enum} = {' '.join(labels)}\n", order=-4)
    pad = " " * (first.column - 1)
    start, end = src.offset(first.line), body[-1].end
    # Raw assembly after a static binding has no tokens. Keep its uses
    # inside the same branch as the binding.
    stop = src.tokens[form["stop"]].start if form["stop"] < len(src.tokens) else len(src.text)
    if call:
        stop = end
    for line, text in enumerate(source_lines(src.text[end:stop])[1:], body[-1].line + 1):
        if text.strip():
            if not text.startswith(pad):
                break
            end = src.offset(line) + len(text.rstrip("\r\n"))
    # Copying the body would append an input at its open end only to the last arm.
    if call or single and len(labels) == 2 and end not in src.added_inputs and first.line == src.position(end)[0]:
        # Spell each selected operand at the call. A new loop would
        # resolve it before the receiving fragment can select it.
        selector = re.compile(r"\b(?:" + "|".join(roles) + r")\b")

        # Start where the enclosing suite begins so an earlier capture
        # can wrap several invocations without crossing this edit.
        prefix = pad if call else ""
        start += len(prefix)

        def branch(render):
            row = indent(prefix + render(start, end), "  ")
            arms = []
            for label in labels:
                when = ("static else" if len(labels) == 2 and arms else
                        f"static if {enum}::{match} == {enum}::{label}")
                arms.extend([pad + when, selector.sub(lambda m: roles[m[0]][label], row)])
            return "\n".join(arms)[len(prefix):]

        src.replace(start, end, branch)
    else:
        key = fresh(taken, "choice")
        rows = ", ".join(" ".join([k, *(v[k] for v in roles.values())]) for k in labels)
        block = (f"{pad}static for {key} {' '.join(roles)} in [{rows}]\n"
                 f"{pad}  static if {enum}::{{{key}}} == {enum}::{match}\n")
        src.replace(start, end, lambda render: block + indent(render(start, end), "    "))


def _field(src, index, name):
    for form in reversed(src.column_inputs):
        if form["first"] <= index < form["stop"]:
            for field, key in enumerate(form["fields"]):
                if key.strip("{}") == name:
                    return form, field


def _outer_column(src, index, root, name, project, uses=None):
    """Carry a projected value with its source field in an enclosing row."""
    root = root.strip("{}")
    if outer := _field(src, index, root):
        form, field = outer
        if values := project(src, form, _values(src, form, field), uses):
            if len(set(values)) == 1:
                return values[0]
            return add(src, form, _alias(src, root, name.strip("{}").replace(".", "_")), values)


def outer_arguments(src, root, name, instances, project):
    # The same instantiate/expand line can run for several outer rows.
    sites = defaultdict(set)
    for use in instances:
        if use.site and root in dict(use.bindings):
            sites[use.site].add(use)
    choices = {}
    for (file, line), uses in sites.items():
        caller = src.files[file]
        if not caller.column_inputs:
            continue
        args = dict(dict(caller.trace("template_actuals")).get(line, ()))
        col, _ = args.get(root, (None, None))
        if col is None:
            continue
        i = caller.index_at(caller.offset(line, col))
        key = caller.tokens[i + int(caller.tokens[i].text == "{")].text
        if value := _outer_column(caller, i, key, name, project, uses):
            choices.update((u, {value}) for u in uses)
    return choices


def _projections(samples, name=None):
    # A computed binding can depend on an outer type just like T.max.
    # Only project a key that determines the value in each instance.
    for key in sorted(set.intersection(*(set(env) for _, env, _ in samples)) - {name}):
        def project(_file, _outer, terms, uses):
            targets = {}
            for use, env, value in samples:
                if uses is not None and use not in uses:
                    continue
                term = env[key]
                if targets.setdefault(term, value) != value:
                    return
            # Keep the original binding for rows where a guard skipped this selector.
            if targets.keys() == set(terms) or (name and targets.keys() <= set(terms)):
                return [targets.get(t, name) for t in terms]

        yield key, project


def _operand_rows(src, form, instances, partial):
    """Use the exact statement row, or match the declaration fields preserved in each expansion."""
    head = src.tokens[form["head"]]
    site = src.path, head.line, head.column

    def caller(use):
        return (use.site, use.bindings, caller(use.parent)) if use and use.site else None

    # Each materialized table restarts its row indices at the original call.
    owners = [caller(use) for use in form.get("uses", ())]

    def group(keys, sample):
        if owners:
            keys = list(zip(owners, keys))
        rows = defaultdict(dict)
        for use, types in instances.items():
            key = (caller(use), sample(use)) if owners else sample(use)
            rows[key][use] = types
        if rows.keys() == set(keys) or (partial and rows.keys() < set(keys)):
            return [rows[k] for k in keys]

    def index(use):
        # A family can run this written selector in multiple generated procedures.
        for k, (at, line, i) in enumerate(use.rows):
            if at == site:
                return (line, i, use.rows[k+1:]) if owners else i

    indices = form["positions"] if owners else range(len(form["rows"] or form["cells"]))
    if owners and form.get("type_columns"):
        # A selected type can depend on an enclosing binder. Project those
        # choices outside this row before considering a separate table per use.
        if rows := group([p[:2] for p in indices], lambda u: (index(u) or ())[:2]):
            return rows
    if rows := group(indices, index):
        return rows
    from .templates import NAME, expand_name

    envs = {u: dict(u.local or u.bindings) for u in instances}
    # Identify a declaration by fields preserved across the enclosing
    # rows. Two written names can select the same place after substitution.
    scopes = []
    if form["contextual"]:
        keys = {k.strip("{}") for outer in src.column_inputs
                if outer["first"] <= form["selector"] < outer["stop"] for k in outer["fields"]}
        if keys:
            contexts = {tuple((k, env[k]) for k in keys if k in env) for env in envs.values()}
            scopes = [dict(context) for context in contexts]

    def expanded(value):
        if scopes and (root := NAME.match(value)):
            names = {expand_name(root[0], scope)[1] for scope in scopes}
            if len(names) != 1:
                return None
            return names.pop() + value[root.end():]
        return value

    columns = {}
    for i, name in enumerate(form["fields"]):
        key = name.strip("{}")
        values = [expanded(v) for v in _values(src, form, i)]
        if None in values:
            continue
        active = {env.get(key) for env in envs.values()}
        if active == set(values) or (partial and active < set(values)):
            columns[key] = values
    if columns:
        return group(list(zip(*columns.values())), lambda u: tuple(envs[u][k] for k in columns))


def operand_column(src, pos, instances, choose, kind, unused, *, reuse):
    """Resolve each operand in the scope immediately outside its row."""
    index = src.index_at(pos)
    for form in reversed(src.column_inputs):
        if not form["first"] <= index < form["stop"]:
            continue
        if rows := _operand_rows(src, form, instances, unused is not None):
            outer = src.tokens[form["selector"]].start
            values = [choose(outer, row, "uses" in form) if row else unused for row in rows]
            if None in values:
                return
            if len(set(values)) == 1:
                return values[0]
            for i, name in enumerate(form["fields"]):
                if reuse and values == _values(src, form, i):
                    return name
            name = _alias(src, form["fields"][0].strip("{}"), kind)
            occupied = {k for f in src.column_inputs for k in f.get("extra", ())}
            return add(src, form, fresh(src.spellings | occupied, name), values)


def argument_type(src, instances, kind):
    """Project a type or worker at a call repeated by an enclosing static loop."""
    samples = [(u, dict(u.bindings), v) for u, values in instances.items() for v in values]
    for key, project in _projections(samples):
        if args := outer_arguments(src, key, kind, instances, project):
            value, = set.union(*args.values())
            return value


def _scalar(src, form, name, samples, select):
    """Pass a computed constant alongside the enclosing row or caller that supplied it."""
    choices = defaultdict(set)
    for use, env in samples:
        choices[use].add(env[name])
    values = set.union(*choices.values())
    if len(values) == 1:
        return values.pop()
    for key, project in _projections([(u, env, env[name]) for u, env in samples], name):
        if column := _outer_column(src, form["selector"], key, name, project):
            return column
        if args := outer_arguments(src, key, name, choices, project):
            choices.update(args)
            break
    request = src.tokens[form["selector"]].start, "integer_cell", choices
    return select(src, {name: request}).get(name, name)


def _integer_targets(src, form, original, names, select, raw, *, local=False):
    def scalar(name, owner=None):
        if name not in form.get("aliases", ()):
            name = name.strip("{}")
        samples = form.get("scalars", {}).get(name)
        if not samples or (not raw and form["aliases"][name] is None):
            return
        if owner is not None:
            samples = [(u, env) for u, env in samples if u == owner]
        if samples:
            return _scalar(src, form, name, samples, select)

    if "uses" in form:
        return [scalar(v, u) or _target(v, names, u, raw) for v, u in zip(original, form["uses"])]
    # A lexical list can still contain T.max for several actual types.
    # Choose the encoding first, so even its signedness can vary per use.
    uses = defaultdict(set)
    for use, member in names:
        uses[member].add(use)
    targets, requests = {}, {}
    for value in dict.fromkeys(original):
        if binding := scalar(value):
            targets[value] = binding
            continue
        owners = uses[value] | uses[value + ".bits"] if raw else uses[value]
        root, dot, member = value.partition(".")
        arguments = {}
        if names and dot and form["contextual"]:
            root = root.strip("{}")

            def project(file, outer, terms, users):
                observed = names if users is None else {k: n for k, n in names.items() if k[0] in users}
                properties = [v + "." + member for v in terms]
                values = _integer_targets(file, outer, properties, observed, select, raw, local=True)
                return values if values != properties else None

            if column := _outer_column(src, form["selector"], root, member, project):
                targets[value] = column
                continue
            if not local:
                arguments = outer_arguments(src, root, member, (u for u, _ in names), project)
        choices = {u: {_target(value, names, u, raw)} for u in owners or arguments or [None]}
        choices.update(arguments)
        values = set().union(*choices.values())
        if len(values) == 1 and not arguments:
            targets[value] = values.pop()
        else:
            requests[value] = src.tokens[form["selector"]].start, "integer_cell", choices
    targets.update(select(src, requests))
    return [targets.get(v, v) for v in original]


def _column(src, form, field, choices, forwarded, kind, renamed, project):
    tokens = src.tokens
    binding = form["fields"][field]
    name = binding.strip("{}")

    def occurs(i):
        return tokens[i].text == name and (binding == name or tokens[i-1].text == "{")

    sites = {i for i in choices if form["first"] <= i < form["stop"] and occurs(i)}
    ref = form["selector"], binding
    needs_alias = ref in forwarded
    names = forwarded.pop(ref, {})
    if not sites and not needs_alias:
        return
    for i in sites:
        names.update(choices.pop(i))
    rows, cells = form["rows"], form["cells"]
    original = _values(src, form, field)
    # A code label or generated name still needs the original spelling.
    split = needs_alias or any(occurs(i) and i not in sites and i not in renamed
                               for i in range(form["first"], form["stop"]))
    qualified = project(form, original, names) if project else [names.get(v, v) for v in original]
    # Draft lists and symbolic tables see outer bindings. Code and record
    # members are literal. Preserve a second path when a label is still used.
    if form["contextual"]:
        outer = {}
        for p in src.column_inputs:
            if p["first"] <= form["selector"] < p["stop"]:
                for key in p["fields"]:
                    ref = (p["selector"], key)
                    outer[key] = outer["{" + key.strip("{}") + "}"] = ref
        for j, v in enumerate(original):
            if v not in outer:
                continue
            if split or rows:
                forwarded.setdefault(outer[v], {}).update(names)
                qualified[j] = _alias(src, v.strip("{}"), kind)
            else:
                site = cells[j][field][0] + int(v.startswith("{"))
                choices.setdefault(site, {}).update(names)
                qualified[j] = v
    if not needs_alias and qualified == original:
        return
    if split:
        alias = add(src, form, _alias(src, name, kind), qualified)
        if kind in ("place", "width"):
            form.setdefault("issued_keys", {})[alias] = binding
        renamed.update(sites)
        for i in sites:
            src.replace(tokens[i].start, tokens[i].end, alias)
        return
    if rows:
        for row, target in zip(rows, qualified):
            row[field] = target
        src.static_lists[tokens[form["selector"]].start] = rows
        return
    for row, value, target in zip(cells, original, qualified):
        if value != target:
            a, b = row[field]
            src.replace(tokens[a].start, tokens[b].end, target)


def _bind(src, choices, kind, renamed, project=None):
    """Resolve inner bindings before outer ones, including inline elements."""
    tokens = src.tokens
    forwarded = {}
    for form in reversed(src.column_inputs):
        if not choices and not forwarded:
            return
        for field in range(len(form["fields"])):
            _column(src, form, field, choices, forwarded, kind, renamed, project)
    for i, names in choices.items():
        t = tokens[i]
        if (target := names.get(t.text, t.text)) != t.text:
            src.replace(t.start, t.end, target)
            if kind == "indexed":
                src.selector_marks[t.start] = len(t.text), target


def digit_rows(src, sites, argument):
    """Keep a static input's spelling for other uses, including names and tests."""
    def project(form, terms, digits):
        pos = src.tokens[form["selector"]].start
        return [digits.get(t) or argument(pos, t) or t for t in terms]

    choices = {i: DIGITS for i in sites}
    _bind(src, choices, "digit", set(), project)
    handled = sites.keys() - choices.keys()
    for i in sorted(choices):
        t = src.tokens[i]
        if t.text in DIGITS:
            handled.add(i)
        elif value := argument(t.start, t.text, sites[i]):
            src.replace(t.start, t.end, value)
            handled.add(i)
    return handled


def _worker_index(src, pos):
    i = src.index_at(pos)
    return i + int(src.tokens[i].text == "{")


def rewrite_cells(src, positions, kind, spell):
    """Project a written cell for one role and keep its other uses unchanged."""
    uses, choices = {}, {}
    columns = {}

    def spellings(form, column):
        key = form["selector"], column
        if key not in columns:
            names = columns[key] = {}
            for j, value in enumerate(_values(src, form, column)):
                if form["contextual"] and (outer := _field(src, form["selector"], value.strip("{}"))):
                    names.update(spellings(*outer))
                else:
                    cell = src.tokens[form["cells"][j][column][0]] if form["cells"] else None
                    if (target := spell(value, cell)) != value:
                        names[value] = target
        return columns[key]

    for pos in positions:
        i = _worker_index(src, pos)
        if (field := _field(src, i, src.tokens[i].text)) and (names := spellings(*field)):
            uses[pos] = i
            choices[i] = names
    _bind(src, choices, kind, set())
    return {pos for pos, i in uses.items() if i not in choices}


def observed_rows(src):
    """A declaration identifies its loop line. A body also identifies the selector column."""
    sites = {}
    for form in src.selectors:
        t = src.tokens[form["selector"]]
        sites[t.line, None] = sites[t.line, t.column] = t
    return [(t, data) for site, data in src.trace("selector_rows") if (t := sites.get(tuple(site)))]


def selected_workers(src):
    """Find calls whose changed spelling belongs to an observed static row."""
    observed = {t for t, _ in src.observed_rows}
    selected = {}
    calls = {p for p, (_, (_, builtin)) in src.trace("value_ops") if not builtin}
    calls.update(p for p, (_, (name, (target, _))) in src.trace("worker_alias") if name != target)
    for pos in calls:
        i = _worker_index(src, pos)
        name = src.tokens[i].text
        keys = {name, "{" + name + "}"} if src.text[pos] == "{" else {name}
        for form in reversed(src.selectors):
            if form["first"] <= i < form["stop"] and keys.intersection(form["fields"]):
                if src.tokens[form["selector"]] in observed:
                    selected[pos] = form["selector"]
                break
    return selected


def quoted_workers(src, owners, select):
    """Write checked worker names in the rows that supply them."""
    choices = defaultdict(dict)
    pending = set()
    for pos, source, name, target in src.value_calls:
        key = pos, owners.get((pos, source)), name, target
        choices[_worker_index(src, pos)][key] = name
        pending.add(key)

    def spelling(keys, value, at=None):
        roles = {target for _, _, _, target in keys}
        if len(roles) > 1:
            if at is not None and all(use for _, use, _, _ in keys):
                values = defaultdict(set)
                for _, use, _, target in keys:
                    values[use].add(target)
                names = select(src, {at: (at, value + "_worker", values)}, caller_scope=True)
                if at in names:
                    return names[at]
            src.review(min(k[0] for k in keys),
                       f"Pass the selected worker at each use of {value} ({', '.join(sorted(roles))}).")
            return value
        return next(iter(roles), value)

    def quote(form, values, names):
        selected = defaultdict(set)
        for key in names:
            _, use, name, _ = key
            selected[use, name].add(key)
        result = []
        for use, value in zip(form.get("uses", [None] * len(values)), values):
            keys = selected[use, value]
            pending.difference_update(keys)
            result.append(spelling(keys, value))
        return result

    _bind(src, choices, "worker", set(), quote)
    direct = defaultdict(set)
    for key in pending:
        pos, _, name, _ = key
        direct[pos, name].add(key)
    for (pos, name), keys in sorted(direct.items()):
        token = src.token_at(pos)
        literal = token.text.strip("`") == name
        target = spelling(keys, name, pos if literal else None)
        if target == name:
            continue
        if literal:
            src.replace(pos, token.end, target)
        else:
            src.review(pos, f"Supply {target} where this generated name calls a declaration.")


def _after(tokens, i):
    left, right = (i - 1, i + 2) if tokens[i-1].text == "{" else (i, i + 1)
    while right < len(tokens) and tokens[right].text == ")" and tokens[left-1].text == "(":
        left, right = left - 1, right + 1
    return right


def integer_operands(src, resolved, select):
    tokens = src.tokens

    def atom(pos):
        i = src.token_index.get(pos)
        if i is not None:
            while tokens[i].text in ("(", "{"):
                i += 1
        return i

    roles = defaultdict(set)
    for pos, read in src.trace("numbers"):
        if read.reason in ("value", "literal", "storedBits", "offset", "amount", "bitInput", "digit", "subtract"):
            roles[atom(pos)].add((pos, read.ty, read.reason))
    members = defaultdict(dict)
    for (pos, key), n in resolved.items():
        members[atom(pos)][key] = n
    bits = {}
    signed, literals, subtractions, operands = {}, {}, {}, {}
    for i in sorted((roles.keys() | members.keys()) - {None}):
        name = tokens[i].text
        if not (column := _field(src, i, name)):
            continue
        form, _ = column
        j = _after(tokens, i)
        values = members[i]
        casts = {r for r in roles[i] if r[2] in ("value", "literal")}
        reasons = {reason for _, _, reason in roles[i]}
        negative = any(n.startswith("-") for n in values.values())
        project = "offset" in reasons or ("storedBits" in reasons and casts)
        raw = project and [t.text for t in tokens[j:j+2]] == [".", "bits"]
        if raw:
            # An encoded literal stayed immediate. A place supplied a word.
            bits[i] = values
            src.replace(tokens[j].start, tokens[j+1].end, "")
            for role in roles[i]:
                if role[2] in ("value", "literal", "offset", "amount"):
                    operands[role] = name if negative and role[1] == "i64" else name + ".bits"
                elif role[2] == "bitInput":
                    operands[role] = name
        elif negative and any(ty == "i64" for _, ty, _ in casts):
            # A signed endpoint can share the same complement with a byte.
            # Preserve the signed width on its row alone.
            signed[i] = {k: f"i64({n})" if n.startswith("-") else n for k, n in values.items()}
            operands.update((role, name) for role in casts if role[1] == "i64")
        elif values or form.get("scalars"):
            # A word input can subtract a magnitude that another use reads
            # as a signed literal. Keep their selected spellings separate.
            (subtractions if "subtract" in reasons else literals)[i] = values
            operands.update((role, name) for role in roles[i] if role[2] == "digit")
    renamed = set()

    def bind(choices, kind, raw=False):
        _bind(src, choices, kind, renamed,
              lambda form, rows, names: _integer_targets(src, form, rows, names, select, raw))

    bind(bits, "bits", raw=True)
    bind(signed, "signed")
    bind(subtractions, "word")
    bind(literals, "value")
    return operands


def _field_end(tokens, i, spelling, bindings):
    while spelling and i < len(tokens):
        piece = tokens[i].text
        i += 1
        if piece == "{" and i + 1 < len(tokens) and tokens[i + 1].text == "}":
            piece = bindings.get(tokens[i].text, "{" + tokens[i].text + "}")
            i += 2
        elif piece in bindings and spelling.startswith(bindings[piece]):
            piece = bindings[piece]
        if not spelling.startswith(piece):
            return
        spelling = spelling[len(piece):]
    return None if spelling else i


def _schema(tokens, i, fields, literal, bindings, renamed):
    """Match selected fields to authored names, types and constants."""
    marker = i - 1
    names = []
    for (field, value), typed in fields:
        name = field.partition(":")[0]
        end = _field_end(tokens, i, name, bindings)
        if end is None:
            return
        label = tokens[i] if end == i + 1 and bindings.get(tokens[i].text) == name else None
        rename = renamed.get(name, "")
        pos = (tokens[end - 1].end, label, rename, field == name) if field == name or rename else None
        names.append((pos, typed[len(name):]))
        rest = field[len(name):] + ("=" + value if value is not None else "")
        i = _field_end(tokens, end, rest, bindings)
        if i is None:
            return
    if literal:
        # Without types the draft counted the marker as a member too.
        start = marker
        while start and tokens[start - 1].line == tokens[marker].line:
            start -= 1
        return (((tokens[marker].start, None, "", True), "\n" + " " * (tokens[start].column + 1)),)
    return tuple(reversed(names))


def _annotate(src, line, rows):
    if len({tuple(pos for pos, _ in schema) for _, schema in rows}) != 1:
        src.review(src.offset(line), "Split these expansions into declarations with separate column layouts")
        return
    # Omit a type only if its right neighbor supplies it in every expansion.
    suffixes = ()
    for column in zip(*(schema for _, schema in rows)):
        pos = column[0][0]
        following, suffixes = suffixes, tuple(suffix for _, suffix in column)
        if pos is None:
            continue
        end, label, rename, inferred = pos
        annotate = inferred and suffixes != following
        if label and (rename or annotate):
            src.replace(label.start, end, "{" + label.text + "}")
        if rename:
            src.replace(end, end, rename, order=-1)
        if not annotate:
            continue
        if len(set(suffixes)) > 1:
            src.column_types[end] = {(*site, suffix[1:]) for (site, _), suffix in zip(rows, suffixes)}
        else:
            suffix = suffixes[0]
            start = end
            if suffix.startswith("\n"):
                while src.text[start - 1] in " \t":
                    start -= 1
            src.replace(start, end, suffix)


def disambiguate(sources):
    """A draft byte column and numeric worker can share both owner and label."""
    tables, used, byte_fields = {}, set(), set()
    for src in sources.values():
        file = str(src.path)
        tables.update(((file, row), (file, owner)) for row, owner in src.bindings["numericSites"])
        for worker, (owner, byte) in src.column_scopes[1]:
            if worker != owner:
                field = ((file, owner), worker[len(owner) + 1:])
                used.add(field)
                if byte:
                    byte_fields.add(field)
    renames = defaultdict(dict)
    for src in sources.values():
        # A single authored label can create several tables. Keep their
        # spellings consistent when one of the expansions needs a new name.
        labels = defaultdict(set)
        for start, (site, (_, fields)) in src.trace("column_schemas"):
            if provider := tables.get(site):
                for j, ((name, _), _) in enumerate(fields):
                    labels[start, j].add((provider, name.partition(":")[0]))
        for fields in labels.values():
            if fields.isdisjoint(byte_fields):
                continue
            suffix = "_number"
            while any((owner, name + suffix) in used for owner, name in fields):
                suffix += "_"
            for owner, name in fields:
                renames[owner][name] = suffix
                used.add((owner, name + suffix))
    return {site: renames[owner] for site, owner in tables.items() if owner in renames}, renames


def _schemas(src, sites):
    # One template row can expand in files with different lexical selections.
    uses = {}
    for start, (site, (selected, fields)) in src.trace("column_schemas"):
        line = src.position(start)[0]
        literal = line in src.code_blocks and all(":" not in ty for _, ty in fields)
        uses.setdefault(line, []).append((site, selected, literal, fields))
    uses = {line: group for line, group in uses.items() if any(s or lit or site in sites for site, s, lit, _ in group)}
    if not uses:
        return
    starts = {}
    for i, t in enumerate(src.tokens):
        if t.text == "columns":
            starts.setdefault(t.line, []).append(i + 1)
    for line, group in uses.items():
        rows = []
        for site, _, literal, fields in group:
            file, row = site
            bindings = src.origins[file][row - 1][4] if src.origins.get(file) else {}
            found = {_schema(src.tokens, i, fields, literal, bindings, sites.get(site, {}))
                     for i in starts.get(line, ())} - {None}
            if len(found) != 1:
                src.review(src.offset(line), "Write the selected column names and types directly on this schema")
                break
            rows.append((site, found.pop()))
        else:
            _annotate(src, line, rows)


_REFERENCE = re.compile(r"([\w{}`]+(?:\s*\.\s*[\w{}`]+)*)(?:\s*\))*\s*(\.)\s*([\w{}`]+)")
_INDEX_TAIL = r"(?:\s*\))*(?=\s*\[)"
_OPERAND = re.compile(r"((?:\(\s*)*)(" + _REFERENCE.pattern + "(?:" + _INDEX_TAIL + r")?|[\w{}`]+" + _INDEX_TAIL + ")")


def _member(row, i):
    return i > 0 and row[i - 1].text == "." or i >= 2 and row[i - 2].text == row[i - 1].text == ":"


def _count_reference(text, pos=0):
    match = inner = _REFERENCE.match(text, pos)
    while inner and inner[3] == "bits":
        inner = _REFERENCE.match(text, pos, inner.end(1))
    return inner if inner and inner[3] == "len" else match


def dimension(value, reads=None):
    """Spell the catalog counts in a substituted array width."""
    def count(operand):
        term = operand[2]
        ref = _count_reference(term)
        if not ref or ref[3] != "len":
            return operand[0]
        if reads is not None:
            reads.append((operand.start(2), ref[1]))
        # Keep arithmetic grouping outside a parenthesized owner.
        groups = operand[1].count("(") - term[:ref.end()].count(")")
        return "(" * groups + ref[1] + "::*.len" + ")" * term.count(")", ref.end())

    return _OPERAND.sub(count, value)


def _ungroup(src, start, end, *, covered=False):
    tokens = src.tokens
    i = src.index_at(start)
    j = src.index_at(end)
    while i and tokens[i-1].text == "(" and j < len(tokens) and tokens[j].text == ")":
        i -= 1
        if i and tokens[i-1].end == tokens[i].start and tokens[i-1].text.isidentifier():
            break
        src.replace(tokens[i].start, tokens[i].end, "")
        src.selector_marks[tokens[i].start] = 1, ""
        if not covered:
            src.replace(tokens[j].start, tokens[j].end, "")
            src.selector_marks[tokens[j].start] = 1, ""
        j += 1
    return tokens[i].start


class _Index(NamedTuple):
    site: tuple
    worker: str
    root: str
    owner: str
    flat: str
    suffix: str = ""
    supplied: bool = True

    def spelling(self, owner, alias=None):
        # Splitting a checked worker introduces a name that a bare template input could capture.
        return owner if self.worker == owner else f"`{alias or owner}`::{self.worker[len(owner) + 1:]}{self.suffix}"


def _bound_selector(src, match, calls):
    src.input_patterns.add(match.start(3))
    _bound_operand(src, match, calls)


def _bound_operand(src, term, calls):
    # The checked owner is concrete. An outer row can bind the same
    # name even when the selected operand came through an indexed input.
    index = src.index_at(term.start())
    for i, (owner, site, rows, value) in enumerate(calls):
        root = re.split(r"::|\.", value, 1)[0]
        if root != value and root.isidentifier() and _field(src, index, root):
            calls[i] = owner, site, rows, "`" + root + "`" + value[len(root):]
    src.member_labels.add(term.start())
    src.input_patterns.add(term.start())
    src.bound_names[term.span()] = [("selected_operand", calls)]


def _choose_selector(src, match, i, uses, pattern=None):
    # A row binding can denote a local place in one row and a table in another.
    bound = re.compile(r"\{(\w+)\}")
    loops = [f for f in src.column_inputs if f["first"] <= i < f["stop"]]

    def substitute(value, env):
        return bound.sub(lambda m: env.get(m[1], m[0]), value)

    def project(form, terms, names):
        rows = zip(*(_values(src, form, j) for j in range(len(form["fields"]))))
        # When an inner loop forwards two fields, resolve both in the outer row.
        aliases = [(key, value) for f in loops if form["first"] <= f["selector"] < form["stop"]
                   for j, key in enumerate(f["fields"]) if len(values := set(_values(src, f, j))) == 1
                   for value in values]
        result = []
        for term, row in zip(terms, rows):
            env = dict(zip(form["fields"], row))
            for key, value in aliases:
                env[key] = env.get(value.strip("{}"), value)
            key = substitute(pattern, env) if pattern else term
            result.append(substitute(names.get(key, term), env))
        return result

    uses = [(site, name, substitute(value, src.origins[site[0]][site[1]-1][4]))
            if src.origins.get(site[0]) else (site, name, value) for site, name, value in uses]
    names = {name: value for _, name, value in uses}
    uniform = len(names) == len({(name, value) for _, name, value in uses})
    if uniform and any(key.strip("{}") == src.tokens[i].text for f in loops for key in f["fields"]):
        _bind(src, {i: names}, "selector", set(), project)
        if pattern:
            src.replace(match.start(), match.start(3), "")
        else:
            src.replace(match.end(1), match.end(), "")
    elif len(values := set(names.values())) == 1 and uniform:
        src.replace(*match.span(), values.pop())
    else:
        _bound_selector(src, match, [(src, site, rows, value) for site, name, value in uses
                                     for rows in src.type_rows.get((match.start(), site, name), [()])])


def _number(src, worker, owner):
    provider = src.bindings["syntax"].get(owner, (str(src.path), owner))
    return src.column_renames.get(tuple(provider), {}).get(worker[len(owner) + 1:], "")


def _dimension_reads(src, observed):
    """Headers can mark the whole count. Type arguments can mark individual operands."""
    from .builtins import layout_operand, type_args

    slots = {pos for pos, (_, part) in src.trace("type_part") if part in ("[", ",")}
    typed = {row[0].line for decl in src.declarations(TYPED) for row in type_rows(*decl) if row}
    for line, row in src.rows.items():
        commas = set()
        count = None
        for i, token in enumerate(row):
            if token.text == "<" and i and row[i-1].text == "array" and (args := type_args(row, i)):
                commas.add(args[0])
                if row[i-1].start in observed:
                    slots.add(args[0])
            if token.text == "[" or token.start in commas:
                count = (line in typed or token.start in slots or
                         (start := layout_operand(row)) is not None and start < i)
            elif token.text in ("]", ">", ">>"):
                count = None
            if count is not None and token.text in ("[", ",", "(", "+", "-", "*", "/", "%") and i+1 < len(row):
                pos = row[i+1].start
                if count or pos in observed:
                    yield pos


def _indexes(src, reads):
    from .templates import NAME

    owners = src.column_owners
    indexes = defaultdict(set)
    for pos, (site, (worker, byte), argument) in src.trace("selected_columns"):
        # An imported template's default can refer to its caller's catalog.
        scope = owners if (worker, byte) in owners else src.files[Path(site[0])].column_owners
        if owner := scope.get((worker, byte)):
            # A.B_x and A_B.x share a flat key. A byte view already selected its family.
            roots = {name for at, name in reads.get(pos, ())
                     if at == site and worker.startswith(name + "_")}
            for root in roots or {owner}:
                group = root if byte else owner
                suffix = "" if byte else _number(src, worker, owner)
                supplied = False
                if argument and (caller := src.files.get(argument[0])):
                    at = caller.offset(*argument[1:])
                    if field := _REFERENCE.match(caller.text, at):
                        # Keep a stem at the supplier. A static row at its use
                        # can replace either the owner or the entire field.
                        stem = group + "_" + field[3]
                        partial = caller is src and at == pos and not suffix and worker.startswith(stem)
                        supplied = field[1] == group and (worker == stem or partial)
                    elif name := NAME.match(caller.text, at):
                        supplied = name[0] == worker
                indexes[pos].add(_Index(site, worker, root, group, owner, suffix, supplied))
    # The flat-worker trace reports only underscored names. Other named
    # tables can share an indexed input with a catalog column.
    for pos, (site, name) in src.trace("table_read"):
        if pos in indexes and "_" not in name:
            indexes[pos].add(_Index(site, name, name, name, name))
    return indexes


class _Selectors:
    def __init__(self, src):
        observed = {pos for pos, (_, name) in src.trace("selected_syntax_read") if "." not in name}
        self.dimensions = set(_dimension_reads(src, observed))
        self.counts = self.dimensions | observed
        self.operations = {p for p, (_, name) in src.trace("selected_syntax_read") if name.endswith(".len")}
        self.reads, self.places = defaultdict(set), defaultdict(set)
        for pos, data in src.trace("selected_catalog_read"):
            self.reads[pos].add(data)
        for pos, data in src.trace("selected_member_shadows"):
            self.places[pos].add(data)
        self.indexed = _indexes(src, self.reads)

    def role(self, pos, site=None):
        # An indexed argument keeps its column spelling. Otherwise a field
        # keeps its local spelling. The worker site resolves any shadow.
        if site and pos in self.operations:
            return "opcode"
        if site and any(at == site for at, _ in self.places.get(pos, ())):
            return "field"
        if pos in self.indexed:
            return "column"
        if not site and pos in self.places:
            return "field"
        if pos in self.reads or pos in self.counts:
            return "count"

    def worker(self, pos, name, site=None):
        values = {r.spelling(r.owner) for r in self.indexed.get(pos, ())
                  if r.worker == name and (site is None or r.site == site)}
        if len(values) == 1:
            return values.pop()

    def spellings(self, pos, site, value, dimension=False):
        role = self.role(pos, site)
        if role == "column":
            names = {r.spelling(r.owner) for r in self.indexed[pos] if r.site == site}
            if names:
                return sorted(names)
        if role == "count" or (dimension and not role):
            if (m := _count_reference(value)) and m[3] == "len":
                return [m[1] + "::*.len" + value[m.end():]]
        return [value]


def selector_sites(sources, arguments, renames):
    """Keep one spelling at the call and pass distinct inputs to its other reads."""
    from .templates import NAME, expand_name

    for src in sources.values():
        src.column_renames = renames
        src.indexed_arguments = defaultdict(dict)
        src.column_owners = {(worker, byte): group for scope in src.column_scopes for worker, (group, byte) in scope}
    selected = {s: _Selectors(s) for s in sources.values()}
    calls = defaultdict(dict)
    split, shared = set(), set()
    for (file, line, col), (_, (path, row, at)) in arguments.items():
        if not (src := sources.get(path)):
            continue
        home, ln, offset = src.authored(file, line, col, dedented=False)
        if not (body := sources.get(home)):
            continue
        pos = body.offset(ln, offset)
        used, supplied = selected[body], selected[src]
        site = file, line
        if not (want := used.role(pos, site)):
            continue
        starts = calls[body, pos]
        starts[site] = min(col, starts.get(site, col))
        arg = src.offset(row, at)
        if want == "column" and src.text.startswith("(", arg):
            # An intermediate call can wrap a name assembled from other inputs.
            first = src.tokens[src.index_at(arg) + 1].start
            if term := NAME.match(src.text, first):
                _ungroup(src, *term.span())
        if not (m := _count_reference(src.text, arg)):
            continue
        formal = NAME.match(body.text, pos)
        if formal and expand_name(formal[0], body.origins[file][line - 1][4])[1].startswith("("):
            want = supplied.role(arg, site) or want
        if m[3] != "len" and (want != "field" or arg not in supplied.indexed):
            continue
        role = supplied.role(arg)
        if role and role != want:
            split.add((body, pos))
            shared.add((src, arg))
        elif want == "count" and not role and not _member(src.tokens, src.index_at(arg)):
            # A folded dimension can be the only use of a caller's catalog.
            src._traces.setdefault("selector_reads", []).append(((row, at), m[1]))
            supplied.counts.add(arg)

    def spellings(used, pos, site, first, value):
        if not value.startswith("(") and "[" not in value:
            return used.spellings(pos, site, value)

        # Each token of a grouped or indexed argument maps to the same body parameter.
        # The expanded column identifies its original selector in the argument.
        def project(match):
            if ref := arguments.get((*site, first + match.start(2))):
                _, (path, row, at) = ref
                src = sources[path]
                names = selected[src].spellings(src.offset(row, at), site, match[2], pos in used.counts)
                if len(names) == 1 and names[0] != match[2]:
                    # Drop grouping around the owner or indexed column.
                    groups = match[1].count("(") - match[2].count(")") + names[0].count(")")
                    return "(" * groups + names[0]
            return match[0]
        return [_OPERAND.sub(project, value)]

    for body, pos in sorted(calls, key=lambda k: (k[0].path, k[1])):
        used = selected[body]
        term = NAME.match(body.text, pos)
        separate = (body, pos) in split
        indexed = pos in used.indexed and term and OPEN_INDEX.match(body.text, term.end())
        if not indexed and not separate:
            continue
        sites = []
        for site, first in sorted(calls[body, pos].items()):
            file, line = site
            _, value = expand_name(term[0], body.origins[file][line - 1][4])
            view = indexed and "[" in value
            if not view and not separate:
                continue
            names = spellings(used, pos, site, first, value)
            if view:
                # A byte view's own index comes before the one in the body.
                body.indexed_arguments[pos][site] = names[0]
            if separate:
                sites.extend((body, site, (), v) for v in names)
        if separate:
            role = "selected_operand" if pos in used.operations or pos in used.places else "catalog_count"
            body.bound_names[term.span()] = [(role, sites)]
    for src, arg in shared:
        supplied = selected[src]
        if arg in supplied.indexed:
            supplied.places.pop(arg, None)
        elif arg in supplied.places:
            supplied.counts.discard(arg)
            supplied.reads.pop(arg, None)
    return selected


def rewrite(src, sites, selected):
    src.dimension_sites = selected.dimensions
    extra, reads = selected.counts, selected.reads
    _schemas(src, sites)

    # A fixed dimension reads the owner. An opcode reads the full name, e.g. bytes.len.
    extra.update(src.offset(*at) for at, _ in src.trace("selector_reads"))
    extra.update(b.start for a, b in pairwise(src.tokens) if a.text == "tabulate")
    used = {r.owner for group in selected.indexed.values() for r in group}
    src.bindings["used"] = sorted(used.union(src.bindings["used"]))
    _selectors(src, reads, selected.indexed, selected.places, extra)
    if src.column_inputs:
        def width(value, cell):
            counts = []
            target = dimension(value, counts)
            if cell and counts:
                src._traces.setdefault("selector_reads", []).extend(
                    (src.position(cell.start + offset), key) for offset, key in counts)
            return target

        widths = selected.dimensions - reads.keys() - selected.indexed.keys()
        rewrite_cells(src, widths, "width", width)


def lexical_catalogs(src):
    """Recover literal labels that no selected declaration exposed."""
    from .calls import call_arguments

    codes = {name for name, site in src.bindings["syntax"].items()
             if isinstance(site, list) and isinstance(site[1], str)}
    skipped = {line for line, (kind, _) in src.trace("inactive_data") if kind == "table"}
    for head, k, rows in src.declarations(("table", "codes")):
        if len(head) == k + 1:
            continue
        owner = head[k + 1].text
        if head[k].text == "codes":
            codes.add(owner)
        elif head[0].line not in skipped:
            continue
        schema = head[k + 2:] or (rows[0] if rows else [])
        if schema and schema[0].text == "columns":
            for cell in filter(None, call_arguments(schema, 1)[0]):
                label = src.text[cell[0].start:cell[-1].end].partition(":")[0].strip()
                src.column_owners.setdefault((owner + "_" + label, False), owner)
    return codes


OPEN_INDEX = re.compile(r"(?:\s*\))*\s*\[")


def call_target(src, row, start, stop):
    if stop >= row[-1].end:
        return False
    following = src.tokens[src.index_at(stop)].text
    head = start == row[0].start or src.tokens[src.index_at(start) - 1].text in ("try", "then", "else", "=>")
    return following == "(" or head and (following.isidentifier() or following in ("{", "`"))


def unobserved(src, row, bindings):
    """Infer lexical column reads only when no checked call selected this row."""
    from .templates import NAME, expand_name

    values = {key: value or "?" for key, value in bindings.items()}
    reads, indexes = {}, {}
    stop, query = 0, 0
    declaring = row[0].text in ("let", "using", "place") or any(t.text == ":=" for t in row)
    for i, token in enumerate(row):
        if token.text in ("=", ":="):
            declaring = False
        if token.text == "<" and (query or i and row[i - 1].text in ("sizeof", "alignof")):
            query += 1
        elif query and token.text in (">", ">>"):
            query = max(0, query - len(token.text))
        pos = token.start
        if pos < stop or _member(row, i):
            continue
        match = _REFERENCE.match(src.text, pos)
        if match and match[3] == "bits" and not OPEN_INDEX.match(src.text, match.end()):
            match = _count_reference(src.text, pos)
        term = match or NAME.match(src.text, pos)
        if not term:
            continue
        stop = term.end()
        raw = match[1] if match else term[0]
        name = expand_name(raw, values)[1]
        if (query or declaring) and name == "?":
            name = raw
        field = expand_name(match[3], values)[1] if match else None
        site = (str(src.path), token.line)
        if OPEN_INDEX.match(src.text, stop):
            worker = name + "_" + field if field else name
            byte = field and src.column_owners.get((worker, True)) == name
            owner = name if byte else src.column_owners.get((worker, False))
            if not owner or owner == worker:
                continue
            suffix = "" if byte else _number(src, worker, owner)
            indexes[pos] = [_Index(site, worker, name if field else owner, owner, owner, suffix)]
            src.bindings["used"].append(owner)
        elif field in ("len", "stride") and name in src.lexical_codes and not call_target(src, row, pos, stop):
            reads[pos] = [(site, name)]
            src.bindings["used"].append(name)
    _selectors(src, reads, indexes, {}, set())


def dotted_read(text, pos):
    term = _count_reference(text, pos)
    return term and (term[3] == "len" or OPEN_INDEX.match(text, term.end()))


def _dotted(value):
    root, bracket, rest = value.partition("[")
    return re.sub(r"\s*\.\s*", ".", root.strip()) + bracket + rest


_HOLE = re.compile(r"(\{\w+\})")


def _flat_reference(src, pos, indexed, shadow):
    """Find the written separator that survives substitution in every checked row."""
    from .numbers import observed_instance
    from .templates import NAME, expand_name

    term = NAME.match(src.text, pos)
    if not term or not (shadow or "{" in term[0]) or not OPEN_INDEX.match(src.text, term.end()):
        return
    bindings = src.expanded_bindings[src.position(pos)[0]]

    def selects(r, owner, field):
        supplied = bindings.get(r.site, {})
        if any(literal in supplied for part in (owner, field) if "{" in part
               for literal in _HOLE.split(part)[::2]):
            return False
        names = ((owner, r.owner), (field, r.worker[len(r.owner) + 1:]))
        for rows in src.type_rows.get((pos, r.site, r.worker), [()]):
            _, instance = observed_instance(src, *r.site, pos, rows)
            env = dict(instance.local or instance.bindings)
            for spelling, label in names:
                # Substitute holes only. A bound literal stem can supply its own separator.
                value = _HOLE.sub(lambda h: expand_name(h[0], env)[1], spelling)
                if value != label:
                    return False
        return True

    for mark in re.finditer(r"\{\w+\}|_", term[0]):
        if mark[0] == "_":
            owner, field = term[0][:mark.start()], term[0][mark.end():]
            if owner and field and all(selects(r, owner, field) for r in indexed):
                # A single field can carry a rename. Other varying labels need
                # the complete selected operand from _forward_index.
                if len({r.suffix for r in indexed}) > 1 and not _HOLE.fullmatch(field):
                    return
                return re.compile(f"({re.escape(owner)})(_)({re.escape(field)})").match(src.text, pos)


def _flat_part(src, i, word, role):
    """Carry a composed name through a row that would capture it after the split."""
    if "{" not in word:
        return f"`{word}`" if role == "owner" and word.isidentifier() else word
    if _HOLE.fullmatch(word):
        return word
    forms = [f for f in src.column_inputs if f["first"] <= i < f["stop"]]

    def keep(form, text):
        names = src.unquoted_names() | {k for f in forms for k in f.get("extra", ())}
        values = [text] * len(form["rows"] or form["cells"])
        return "{" + add(src, form, fresh(names, "column_" + role), values) + "}"

    parts = _HOLE.split(word)
    holes, fixed = {h[1:-1] for h in parts[1::2]}, parts[::2]
    capture = None
    for form in reversed(forms):
        keys = form["fields"]
        if not holes.isdisjoint(keys):
            break
        if any(k in fixed or "{" in k or k.startswith(fixed[0]) and k.endswith(fixed[-1]) for k in keys):
            capture = form

    # Until all inputs are bound, protect individual literal parts.
    for j, literal in enumerate(fixed):
        if not literal:
            continue
        for form in forms:
            if form is capture:
                break
            if any(k == literal or "{" in k for k in form["fields"]):
                parts[2*j] = keep(form, literal)
                break
    word = "".join(parts)
    return keep(capture, word) if capture else word


def _input_member(src, pos, field, indexed, shadow):
    """Use one replacement per written value when all selected rows agree."""
    from .numbers import observed_instance
    from .templates import NAME, expand_name

    term = NAME.match(src.text, pos)

    def value(site, rows):
        env, _ = observed_instance(src, *site, pos, rows)
        return _dotted(expand_name(term[0], env)[1])

    # The index can be part of the supplied value or written after the input.
    uses = []
    for site, rows, selected in src.member_terms[pos]:
        old = value(site, rows)
        _, bracket, rest = old.partition("[")
        uses.append((site, rows, old, selected + bracket + rest))
    if not indexed or not OPEN_INDEX.match(src.text, term.end()):
        for site, name in shadow:
            for rows in src.type_rows.get((pos, site, name), [()]):
                old = value(site, rows)
                if not indexed or "[" not in old:
                    uses.append((site, rows, old, old))

    form, column = field
    names = {old: new for _, _, old, new in uses}
    uniform = all(names[old] == new for _, _, old, new in uses)
    indirect = any(_dotted(v) not in names and not _field(src, form["selector"], ref[1].strip("{}"))
                   for v in _values(src, form, column) if (ref := _count_reference(v)))
    if uniform and not indirect:
        return names

    # One worker can see a local field where another sees a catalog.
    # Retain literals and explicit codes supplied to the other workers.
    selected = [(src, site, rows, new) for site, rows, _, new in uses]
    active = {site for site, _, _, _ in uses}
    for site, env in src.expanded_bindings[src.position(pos)[0]].items():
        if site not in active:
            key, literal = expand_name(term[0], env)
            if key in env:
                selected.append((src, site, (), literal))
    _bound_operand(src, term, selected)


def caller_catalog(src, file, name):
    return file != str(src.path) and name not in src.bindings["syntax"]


def _forward_index(src, pos, indexed, shadow):
    """Pass a selected column whose name or catalog comes from the caller."""
    from .templates import NAME

    term = NAME.match(src.text, pos)
    if not term or not OPEN_INDEX.match(src.text, term.end()):
        return False
    external = any(r.worker == term[0] and r.owner != r.worker and caller_catalog(src, r.site[0], r.owner)
                   for r in indexed)
    if not external and all(r.worker in (r.owner, term[0]) for r in indexed):
        return False
    _ungroup(src, *term.span())
    if not external and not shadow and all(r.supplied for r in indexed):
        return False

    members = defaultdict(list)
    for site, rows, name in src.member_terms.get(pos, ()):
        members[site, name.partition(".")[0]].append((rows, name))
    complete = src.indexed_arguments.get(pos, {})
    uses = [(src, site, (), value) for site, value in complete.items()]
    for site, name in sorted(shadow):
        if site in complete:
            continue
        terms = members.get((site, name))
        if not terms:
            terms = [(rows, name) for rows in src.type_rows.get((pos, site, name), [()])]
        uses.extend((src, site, rows, value) for rows, value in terms)
    for r in sorted(indexed):
        src.files[Path(r.site[0])].bindings["used"].append(r.owner)
        if r.site in complete:
            continue
        # The same column can have both dotted and flat reads at one site.
        key = r.owner + "::" + r.worker[len(r.owner) + 1:]
        groups = [rows for rows, _ in members.get((r.site, key), ())]
        groups.extend(src.type_rows.get((pos, r.site, r.worker), ()))
        uses.extend((src, r.site, rows, r.spelling(r.owner)) for rows in groups or [()])
    if complete and src.position(pos)[0] not in src.template_lines:
        # The function supplies its column directly. Rows in the callee
        # already have their own checked selections.
        values = {value for _, _, _, value in uses}
        if len(values) == 1:
            src.replace(*term.span(), values.pop())
            return True
    _bound_operand(src, term, uses)
    return True


def _selectors(src, reads, indexes, places, extra):
    tokens = src.tokens
    cells, counts = {}, {}
    for pos in sorted(extra | reads.keys() | indexes.keys()):
        if pos in src.row_codes and not dotted_read(src.text, pos):
            for r in indexes.get(pos, ()):
                src.files[Path(r.site[0])].bindings["used"].append(r.owner)
            continue
        labels = reads.get(pos, ())
        indexed = indexes.get(pos, ())
        shadow = places.get(pos, ())
        i = src.index_at(pos)
        if i == len(tokens):
            continue
        if tokens[i].text == "{":
            i += 1
        match = _REFERENCE.match(src.text, pos) if indexed else _count_reference(src.text, pos)
        if not match and indexed:
            match = _flat_reference(src, pos, indexed, shadow)
        if not match and indexed and _forward_index(src, pos, indexed, shadow):
            continue
        if not match and pos in src.member_terms and (field := _field(src, i, tokens[i].text)):
            if names := _input_member(src, pos, field, indexed, shadow):
                (cells if indexed else counts)[i] = names
            continue
        if not match:
            if indexed:
                _ungroup(src, pos, tokens[i].end)
                names = cells.setdefault(i, {})
                for r in sorted(indexed):
                    names[r.worker] = r.spelling(r.flat)
            continue
        root, dot, suffix = match.groups()
        if not indexed and suffix not in ("len", "stride") and not (labels and "{" in suffix):
            continue
        if indexed:
            # Indexed table reads count cells. The draft byte-offset trace
            # omits accesses compiled directly from the selected schema.
            if opening := OPEN_INDEX.match(src.text, match.end()):
                at = opening.end() - 1
                src._traces.setdefault("byte_index", []).extend(
                    (at, (r.site, ("read", False, False))) for r in indexed)
            tails = {r.suffix for r in indexed}
            if not shadow and len(tails) > 1 and re.fullmatch(r"\{\w+\}", suffix):
                j = src.index_at(match.start(3) + 1)
                _choose_selector(src, match, j, [(r.site, r.worker, r.spelling(r.owner)) for r in indexed],
                                 root + "_" + suffix)
                continue
            selected = "{" in suffix or match.start(3) in src.member_terms
            if not shadow and len(tails) == 1 and all(
                    r.worker != r.owner and (selected or r.worker == r.owner + "_" + suffix or
                                             r.supplied and root == r.owner and r.worker.startswith(root + "_" + suffix))
                    for r in indexed):
                start = _ungroup(src, pos, match.end(1))
                _ungroup(src, start, match.end())
                if dot == "_":
                    for group, role in ((1, "owner"), (3, "label")):
                        word = _flat_part(src, i, match[group], role)
                        if word != match[group]:
                            src.replace(*match.span(group), word)
                src.replace(*match.span(2), "::")
                src.selector_marks[match.start(2)] = 1, "::"
                if tail := tails.pop():
                    src.replace(match.end(), match.end(), tail)
                    src.selector_marks[match.start(3)] = len(suffix), suffix + tail
                continue
            uses = []
            for r in sorted(indexed):
                root = r.root if "{" in suffix else r.worker.removesuffix("_" + suffix)
                value = root + "::" + suffix + r.suffix if root == r.owner and "{" in suffix else r.spelling(r.owner)
                uses.append((r.site, root, value))
        elif not shadow:
            _ungroup(src, pos, match.end(1))
            # The full reference can project .bits from a count. A fixed
            # width needs the count itself, including any outer grouping.
            if pos in extra and (stop := _REFERENCE.match(src.text, pos).end()) > match.end():
                close = ")" * src.text.count(")", match.end(), stop)
                src.replace(match.end(), stop, close)
                src.selector_marks[match.end()] = stop - match.end(), close
            start = match.start(2)
            end, role = (match.end(), "::*.len") if suffix == "stride" else (start + 1, "::*.")
            src.replace(start, end, role)
            src.selector_marks[start] = end - start, role
            continue
        else:
            uses = [(site, name, name + "::*.len") for site, name in labels]
        uses.extend((site, name.removesuffix("_" + suffix), name) if dot == "_" else
                    (site, name, name + "." + suffix) for site, name in shadow)
        start = _ungroup(src, pos, match.end(1), covered=True)
        if indexed:
            _ungroup(src, start, match.end())
            # A row can select either a record field or a catalog column.
            # Preserve the resolved separator and field together.
            if shadow and (terms := src.member_terms.get(match.start(3))):
                _bound_selector(src, match, [(src, at, rows, term) for at, rows, term in terms])
                continue
        _choose_selector(src, match, i, uses)

    def project(form, values, names):
        def spelling(value):
            if form["contextual"] and (ref := _count_reference(value)):
                def property_(file, outer, terms, _):
                    paths = [name + value[ref.end(1):] for name in terms]
                    targets = project(outer, paths, names)
                    if targets == paths:
                        return None
                    # Keep the original binding when all rows select the same
                    # property. A literal owner here could bind another column.
                    suffix = targets[0].removeprefix(terms[0])
                    if suffix.startswith("::") and all(target == name + suffix for name, target in zip(terms, targets)):
                        return [ref[1] + suffix] * len(terms)
                    return targets

                if projected := _outer_column(src, form["selector"], ref[1], ref[3], property_):
                    return projected
            if target := names.get(_dotted(value)):
                return target
            root, index, rest = value.partition("[")
            return names.get(_dotted(root), root) + index + rest
        return [spelling(value) for value in values]

    _bind(src, cells, "indexed", set(), project)
    _bind(src, counts, "width", set(), project)
