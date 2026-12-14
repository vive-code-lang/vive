"""Retain the schemas, workers and integer values selected by draft static rows."""
from bisect import bisect_left
from collections import defaultdict

DIGITS = {"true": "1", "false": "0"}


def _alias(src, name, kind):
    alias = name + "_" + kind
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


def _add(src, form, name, values):
    """Append a column once, including the delimiters between ungrouped rows."""
    extra = form.setdefault("extra", {})
    while name in extra:
        if extra[name] == values:
            return name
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
            return _add(src, form, _alias(src, root, name.strip("{}").replace(".", "_")), values)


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
        i = bisect_left(caller.tokens, caller.offset(line, col), key=lambda t: t.start)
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


def argument_type(src, instances, pos=None):
    """Choose a width at one call repeated by an enclosing static loop."""
    index = bisect_left(src.tokens, pos, key=lambda t: t.start) if pos is not None else None
    samples = [(u, dict(u.bindings if index is None else u.local or u.bindings), v)
               for u, values in instances.items() for v in values]
    for key, project in _projections(samples):
        if index is not None and (value := _outer_column(src, index, key, "type", project)):
            return value
        if args := outer_arguments(src, key, "type", instances, project):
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
        alias = _add(src, form, _alias(src, name, kind), qualified)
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
    i = bisect_left(src.tokens, pos, key=lambda t: t.start)
    return i + int(src.tokens[i].text == "{")


def observed_rows(src):
    """A declaration identifies its loop line. A body also identifies the selector column."""
    sites = {}
    for form in src.selectors:
        t = src.tokens[form["selector"]]
        if t.text.isidentifier() or t.text in ("{", "["):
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
    indices = {t.start: i for i, t in enumerate(src.tokens)}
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
        token = src.tokens[indices[pos]]
        target = spelling(keys, name, pos if token.text == name else None)
        if target == name:
            continue
        if token.text == name:
            src.replace(pos, token.end, target)
        else:
            src.review(pos, f"Supply {target} where this generated name calls a declaration.")


def _after(tokens, i):
    return i + (2 if tokens[i - 1].text == "{" else 1)


def _shift_types(src, atom, select, instance):
    """Keep the old result domain. An immediate can lie outside the count's domain."""
    events = src.trace("numbers")
    counts = {r.last: atom(pos) for pos, r in events if r.reason == "shiftCount"}
    widths = defaultdict(lambda: defaultdict(set))
    operands, places = {}, defaultdict(lambda: defaultdict(set))
    for pos, read in events:
        if read.reason not in ("shift", "shiftPeer"):
            continue
        i = atom(pos)
        _, use = instance(src, *read.first[:2], pos)
        widths[i][use].add(read.ty)
        if read.reason == "shift" and read.last in counts:
            operands[i] = counts[read.last]
    for pos, (name, ty) in src.trace("shift_input"):
        places[atom(pos)][name].add(ty)

    def carrier(i, column, slots, values, raw):
        form, field = column
        original = _values(src, form, field)
        results, key = None, None
        if (count := operands.get(i)) is not None:
            key = src.tokens[count].text
            stored = places[count]
            # An expanded T(4) can also come from one grouped input.
            # Only a written call head supplies its type independently.
            after = _after(src.tokens, count)
            direct = (after < len(src.tokens) and src.tokens[after].text == "("
                      and stored and all(types == {name} for name, types in stored.items()))

            def project(_src, _form, terms, _uses):
                if direct:
                    return terms
                if all(len(stored.get(t, ())) == 1 or t.isdigit() for t in terms):
                    return [next(iter(stored[t])) if t in stored else "word" for t in terms]

            if key in form["fields"]:
                results = project(src, form, _values(src, form, form["fields"].index(key)), None)
            elif direct:
                results = [key] * len(original)
            elif ty := _outer_column(src, form["selector"], key, "type", project):
                results = [ty] * len(original)
        if results is None:
            types = set.union(*widths[i].values())
            if len(types) == 1:
                ty, = types
            else:
                request = src.tokens[i].start, "operand_type", widths[i]
                if not (ty := select(src, {i: request}).get(i)):
                    return
            results = [ty] * len(original)
        if slots:
            selected = _integer_targets(src, form, original, values, select, raw)
            for j, (before, after) in enumerate(zip(original, selected)):
                if raw:
                    if after.endswith(".bits") or after.startswith("word("):
                        results[j] = "word"
                elif before == after and not (before[0].isdigit() or before in DIGITS or before in form.get("scalars", ())):
                    domains = places[i].get(before, slots)
                    if len(domains) != 1:
                        src.review(src.tokens[i].start, "Pass each stored shift operand's type explicitly.")
                        return
                    results[j], = domains
        if len(set(results)) == 1:
            return results[0]
        if key in form["fields"] and results == _values(src, form, form["fields"].index(key)):
            return key
        return _add(src, form, _alias(src, src.tokens[i].text, "type"), results)

    return carrier


def integer_operands(src, resolved, select, instance):
    tokens = src.tokens
    indices = {t.start: i for i, t in enumerate(tokens)}

    def atom(pos):
        i = indices.get(pos)
        if i is not None:
            while tokens[i].text in ("(", "{"):
                i += 1
        return i

    roles = defaultdict(set)
    for pos, read in src.trace("numbers"):
        if read.reason in ("value", "literal", "storedBits", "shift", "shiftSlot", "offset", "amount", "bitInput", "digit", "subtract"):
            roles[atom(pos)].add((pos, read.ty, read.reason))
    members = defaultdict(dict)
    for (pos, key), n in resolved.items():
        members[atom(pos)][key] = n
    shift_type = _shift_types(src, atom, select, instance)
    bits = {}
    signed, literals, subtractions, operands = {}, {}, {}, {}
    for i in sorted((roles.keys() | members.keys()) - {None}):
        name = tokens[i].text
        if not (column := _field(src, i, name)):
            continue
        form, _ = column
        j = _after(tokens, i)
        while j < len(tokens) and tokens[j].text == ")":
            j += 1
        values = members[i]
        casts = {r for r in roles[i] if r[2] in ("value", "literal")}
        reasons = {reason for _, _, reason in roles[i]}
        negative = any(n.startswith("-") for n in values.values())
        project = "offset" in reasons or ("storedBits" in reasons and casts)
        raw = project and [t.text for t in tokens[j:j+2]] == [".", "bits"]
        if "shift" in reasons:
            slots = {ty for _, ty, reason in roles[i] if reason == "shiftSlot"}
            if carrier := shift_type(i, column, slots, values, raw):
                for role in roles[i]:
                    if role[2] in ("shift", "shiftSlot"):
                        operands[role] = carrier if role[2] == "shift" else None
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


def _schema(tokens, i, fields, literal, bindings):
    """Match selected fields to authored names, types and constants."""
    marker = i - 1
    names = []
    for (field, value), typed in fields:
        name = field.partition(":")[0]
        end = _field_end(tokens, i, name, bindings)
        if end is None:
            return
        label = tokens[i] if end == i + 1 and bindings.get(tokens[i].text) == name else None
        pos = (tokens[end - 1].end, label) if field == name else None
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
        return (((tokens[marker].start, None), "\n" + " " * (tokens[start].column + 1)),)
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
        if pos is None or suffixes == following:
            continue
        end, label = pos
        if label:
            src.replace(label.start, end, "{" + label.text + "}")
        if len(set(suffixes)) > 1:
            src.column_types[end] = {(*site, suffix[1:]) for (site, _), suffix in zip(rows, suffixes)}
        else:
            suffix = suffixes[0]
            start = end
            if suffix.startswith("\n"):
                while src.text[start - 1] in " \t":
                    start -= 1
            src.replace(start, end, suffix)


def _schemas(src):
    # One template row can expand in files with different lexical selections.
    uses = {}
    for start, (site, (selected, fields)) in src.trace("column_schemas"):
        line = src.position(start)[0]
        literal = line in src.code_blocks and all(":" not in ty for _, ty in fields)
        uses.setdefault(line, []).append((site, selected, literal, fields))
    uses = {line: group for line, group in uses.items() if any(s or lit for _, s, lit, _ in group)}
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
            found = {_schema(src.tokens, i, fields, literal, bindings) for i in starts.get(line, ())} - {None}
            if len(found) != 1:
                src.review(src.offset(line), "Write the selected column names and types directly on this schema")
                break
            rows.append((site, found.pop()))
        else:
            _annotate(src, line, rows)


def rewrite(src):
    _schemas(src)
    reads = src.trace("columns")
    if not reads:
        return
    owners = {(worker, byte): group for scope in src.column_scopes for worker, (group, byte) in scope}
    indices = {t.start: i for i, t in enumerate(src.tokens)}
    used = set(src.bindings["used"])
    choices = {}
    for start, (worker, byte) in reads:
        group = owners.get((worker, byte))
        if not group:
            continue
        i = indices.get(start)
        if i is None:
            continue
        tokens = src.tokens[i:i+3]
        head = tokens[0].text
        after = tokens[1].text if len(tokens) > 1 else ""
        # A qualified byte access already distinguishes A.B_x from A_B.x.
        if byte and after == ".":
            continue
        used.add(group)
        if head == group and after == ".":
            continue
        selector = group if group == worker else group + "." + worker[len(group) + 1:]
        if after == "[" or (head == "{" and tokens[2].text == "}"):
            if head == "{":
                i += 1
            choices.setdefault(i, {})[worker] = selector
        elif head == worker and selector != worker:
            src.replace(start, tokens[0].end, selector)
        elif after == "." and head + "_" + tokens[2].text == worker:
            src.replace(start, tokens[2].end, selector)
        elif after == "{" and head.startswith(group + "_"):
            dot = start + len(group)
            src.replace(dot, dot + 1, ".")
    _bind(src, choices, "indexed", set())
    src.bindings["used"] = sorted(used)
