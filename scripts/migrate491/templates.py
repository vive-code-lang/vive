"""Preserve draft template visibility, operand evaluation and fragment selection."""
from itertools import chain, groupby, pairwise
import re

from .products import indent_rows


def forwarded_ranges(src):
    braced = {(line, name[1:-1]) for line, (name, _) in src.trace("template_formal") if name.startswith("{")}
    for line, col, paren, required, keys in src.trace("template_ranges"):
        # The draft forwarded the exact spelling. A braced formal and
        # a bare selection of the same name can supply different values.
        header = src.template_lines.get(line)
        supplied = src.worker_roles.forwarded.get(line, {})
        for i, key in enumerate(required):
            if key in supplied or key.startswith("{") or (header, key) in braced:
                required, keys = required[:i], required[i:] + keys
                break
        yield line, col, paren, required, [supplied.get(key, key) for key in keys]


def rewrite(src):
    for call in src.shared_calls.values():
        call.forward()
    # Preserve the draft's operand boundaries and its compact spelling of names.
    joins = {src.offset(line, col) for line, col in src.trace("template_join")}
    arguments = {src.offset(line, col) for line, args in src.trace("template_actuals")
                 for _, (col, _) in args[1:] if col is not None}
    for pos in (arguments | joins) & src.token_index.keys():
        left = src.tokens[src.token_index[pos] - 1]
        if pos in joins:
            if comment := src.text[left.end:pos].strip():
                end = src.rows[left.line][-1].end
                src.replace(end, end, " " + comment, order=pos)
            src.replace(left.end, pos, "")
        elif left.end == pos and left.text not in (",", "("):
            src.replace(pos, pos, " ")
    for line in src.trace("template_headers"):
        pos = src.offset(line)
        src.replace(pos, pos, "pub ")
    for line, first, stop in src.trace("template_inputs"):
        # A draft text operand can execute zero or many times. An :expr
        # annotation already requested one inferred private binding.
        src.replace(src.offset(line, first), src.offset(line, stop),
                    "syntax " if first == stop else "")
    choices = {}
    for line, col, expand in src.trace("templates"):
        choices.setdefault(src.offset(line, col), set()).add(expand)
    for pos, uses in choices.items():
        if len(uses) > 1:
            src.review(pos, "This row calls a procedure in one expansion and a fragment in another")
        elif True in uses:
            src.replace(pos, pos, "expand ")
    ranges = {}
    for line, col, paren, required, keys in forwarded_ranges(src):
        # A trailing draft default was forwarded too. Preserve that choice
        # with explicit operands, keeping the marker for any required prefix.
        names = ([".."] if required else []) + keys
        spelling = (", " if paren else " ").join(names) if keys else ".."
        pos = src.offset(line, col)
        ranges.setdefault(pos, set()).add(src.forwarded_heads.get(pos, spelling))
    for pos, spellings in ranges.items():
        if spellings == {".."}:
            continue
        if len(spellings) > 1 or src.text[pos:pos+2] != "..":
            src.review(pos, "Supply each defaulted template argument forwarded at this expansion")
        else:
            src.replace(pos, pos+2, spellings.pop())
    _bindings(src)


def _actuals(caller, row, qualified):
    tokens = {t.column: t for t in row}
    supplied, defaults = {}, {}
    line = row[0].line
    enclosing = caller.worker_roles.forwarded.get(line, {}) | caller.renamed_formals.get(caller.template_lines.get(line), {})
    instances = (args for line, args in caller.trace("template_actuals") if line == row[0].line)
    for key, (col, value) in chain.from_iterable(instances):
        if col is None:
            defaults.setdefault(key, set()).add(qualified.get((key, value), value))
        elif key not in supplied:
            # Every forwarded operand shares the draft's one marker.
            name = enclosing.get(key, key)
            operand = tokens.pop(col, name)
            if not isinstance(operand, str) and operand.text == "..":
                caller.forwarded_heads[operand.start] = name
            supplied[key] = operand
    for line, col, _, required, optional in caller.trace("template_ranges"):
        if line == row[0].line and not required and not optional:
            _remove_range(caller, row, col)
    return supplied, defaults


def _arguments(order, added, inherited, supplied, defaults, needs):
    inherited = inherited - supplied.keys()
    later = added - inherited
    given, hidden = supplied.keys() | later, set(inherited)
    values = {k: k for k in added}
    provider = inherited | {k for k in added & supplied.keys() if supplied[k] != k}
    for key in order:
        later.discard(key)
        if key not in defaults:
            continue
        choices = defaults[key]
        if len(choices) == 1:
            values[key] = next(iter(choices))
        else:
            # Keep a varying default implicit across all static iterations.
            hidden.add(key)
        value = " ".join(choices)
        declared = needs.get(key, set())
        refers = declared | set(re.findall(r"\w+", value))
        # Only the provider can name a private declaration or a saved
        # argument. A caller override binds subsequent defaults.
        if refers & provider or declared - added or "\n" in value:
            hidden.add(key)
        if refers & later:
            given.add(key)
    spaces = (list(keys) for fixed, keys in groupby(order, given.__contains__) if not fixed)
    gap = max((s for s in spaces if hidden.issubset(s)),
              key=lambda s: (len(s), s[-1] == order[-1]), default=[])
    if hidden and not gap:
        return None
    values.update(supplied)
    if gap:
        start = order.index(gap[0])
        tail = order[start + len(gap):]
        order = order[:start] + ([".."] if tail else []) + tail
        values[".."] = ".."
    return [values[k] for k in order]


def _orders(row, first, header, mixed, actuals, fallback, needs):
    order = []
    for key, needed in needs.items():
        order.extend(sorted(needed.difference(order)))
        order.append(key)
    order.extend(sorted(mixed - set(order)))
    added = [k for k in order if k in mixed]
    if fallback:
        # Place related members together, after any family supplying them.
        start = next((i for i, key in enumerate(order) if key in mixed), len(header))
        owners = {k for v in fallback.values() for m in _PART.finditer(v.partition("::")[0])
                  for k in (m[0], m[1]) if k}
        for i, name in enumerate(header):
            if name in owners:
                start = max(start, i + 1)
        # Keep inputs selected by the same callers beside each other so
        # private owners can stay inside a single omitted range.
        together = {}
        for key in sorted(added, key=lambda k: k not in owners):
            uses = tuple(key in supplied for supplied, _ in actuals.values())
            together.setdefault(uses, []).append(key)

        def group_order(groups):
            keys = [k for uses in groups for k in together[uses]]
            return list(header)[:start] + keys + list(header)[start:], None

        yield group_order(together)
        # Put less frequently supplied defaults beside the omitted owners.
        groups = sorted(together, key=lambda uses: (owners.isdisjoint(together[uses]), sum(uses)))
        yield group_order(groups)
        # A field supplied everywhere can lead the private defaults.
        yield group_order(sorted(groups, key=lambda uses: not all(uses)))
    yield order, None

    if fallback:
        # A caller with an open gap must keep omitting inputs until
        # its last private default. Try each end, opening the fewest
        # new gaps first. Owners still precede defaults that use them.
        fixed = [g for g in groups if not owners.isdisjoint(together[g])]
        gaps = {g: {i for i, given in enumerate(g) if not given}
                for g in reversed(groups[len(fixed):])}
        for start_group in gaps:
            remaining = gaps.copy()
            pending = remaining.pop(start_group)
            path = [start_group]
            while remaining:
                need = pending & set.union(*remaining.values())
                group = next((g for g, callers in remaining.items() if need <= callers), None)
                if group is None:
                    break
                pending = remaining.pop(group)
                path.append(group)
            else:
                yield group_order(fixed + path)

    yield list(header) + added, None

    # Group independent defaults omitted by every caller next to the
    # lexical owners. This keeps saved arguments inside the one gap,
    # without changing any caller's explicit operand order.
    omitted = [set(d) for _, d in actuals.values()]
    shared, defaulted = set.intersection(*omitted), set.union(*omitted)
    fixed = [k for k in header if k not in defaulted]
    keys = [k for k in header if k in defaulted]
    if fixed + keys == list(header):
        yield fixed + added + keys, None
    ordered = sorted(keys, key=lambda k: k not in shared)
    if not fixed or ordered == keys:
        return
    if move := move_defaults(row, first, header, keys, ordered):
        yield fixed + added + ordered, move


def move_defaults(row, first, header, keys, ordered):
    """Move complete, independent defaults with their nested source edits."""
    bounds = []
    for key in keys:
        prev = row[row.index(header[key])-1]
        bounds.append(prev.start if prev.text == "," else prev.end)
    bounds.append(row[-1].start if parenthesized(row, first) else row[-1].end)
    cells = dict(zip(keys, pairwise(bounds)))
    for k, (_, stop) in cells.items():
        if any(t.text in keys for t in row if header[k].end <= t.start < stop):
            return

    def move(render):
        return "".join(render(*cells[k]) for k in ordered)

    return bounds[0], bounds[-1], move


def lexical_defaults(src, row, first, inputs, rows, private, mixed, members):
    """Retain lexical owners for some callers and supply overrides for others."""
    columns = {col: key for line, (key, col) in src.trace("template_formal") if line == row[0].line}
    header = {columns[t.column]: t for t in row[first:] if t.column in columns}
    required = [k for k in inputs if k not in mixed]
    qualified = src.qualified_defaults.get(row[0].line, {})
    fallback = {name: value for name, (value, _) in members.items()}
    actuals = {s: _actuals(*rows[s], qualified) for s in private}
    for name, (_, overrides) in members.items():
        for site, value in overrides.items():
            supplied, defaults = actuals[site]
            defaults.pop(name, None)
            operand = supplied.get(name, "")
            if not isinstance(operand, str) and operand.text == "..":
                # Keep the marker as the insertion point for other inputs.
                rows[site][0].forwarded_heads[operand.start] = value
            else:
                supplied[name] = value
    # An expanded default may no longer show the earlier input it reads.
    # Use the rewritten declaration for both ordering and keeping the gap.
    added = mixed - header.keys()
    stops = [t.start for t in header.values()][1:] + [row[-1].end]
    needs = {}
    for (key, token), stop in zip(header.items(), stops):
        text = src.apply((token.end, stop))
        # The trace can spell a composed default using a caller's formal
        # instead of its eventual value. Keep the composition in the gap.
        # A projected input already has a per-caller choice of spelling.
        names = added | needs.keys() if "{" in text and key not in mixed else added
        needs[key] = names.intersection(re.findall(r"\w+", text))
    for order, move in _orders(row, first, header, added, actuals, fallback, needs):
        plans = {}
        for site, (supplied, defaults) in actuals.items():
            inherited = private[site] & mixed
            plan = _arguments(order, mixed, inherited, supplied, defaults, needs)
            # Spell accessible members until private defaults fit in one gap.
            for key in order:
                if plan is not None:
                    break
                if key not in inherited or key not in fallback:
                    continue
                if fallback[key].partition("::")[0] in rows[site][0].bindings["syntax"]:
                    inherited.remove(key)
                    supplied = supplied | {key: fallback[key]}
                    plan = _arguments(order, mixed, inherited, supplied, defaults, needs)
            plans[site] = plan
        if any(a is None for a in plans.values()):
            continue
        if move:
            src.replace(*move)
        formals = [inputs[n] for n in required]
        formals.extend(header[k] if k in header else inputs[k] + "=" + fallback.get(k, k) for k in order)
        yield src, row, first, formals
        for site, fields in plans.items():
            caller, actual = rows[site]
            # An explicit trailing default can name an imported table.
            caller.bindings["used"].extend(k for k in fields
                                           if isinstance(k, str) and k in caller.bindings["syntax"])
            yield caller, actual, argument_start(actual), required + fields
        return
    for site, (_, defaults) in actuals.items():
        if varying := next((k for k, values in defaults.items() if len(values) > 1), None):
            caller, actual = rows[site]
            caller.review(actual[0].start, f"Pass '{varying}' explicitly for each static row")
            return
    src.review(row[0].start, "Give these callers separate templates to retain their private defaults.")


def parameter_tokens(labels, row):
    if "<" not in labels or ">" not in labels:
        return
    start = labels.index("<")
    prefix = labels[:start]
    heads = {"fn", "proc", "signature", "type", "struct", "record", "variant", "resource", "interface", "dynamic", "impl"}
    if not heads.intersection(prefix) or {"(", ":", "="}.intersection(prefix):
        return
    for i in range(start + 1, labels.index(">")):
        if labels[i - 1] in ("<", ","):
            end = next(j for j in range(i, len(labels)) if labels[j] in (":", ",", ">"))
            yield row[i], "".join(labels[i:end])


_PART = re.compile(r"\{(\w+)\}|`\w+`|\w+")
NAME = re.compile(f"(?:{_PART.pattern})+")


def expand_name(name, values):
    # The first part supplies the scope of a composed name.
    def key(match):
        return match[0] if match[0] in values else match[1]

    if "{" in name:
        first = _PART.match(name)
        source = key(first) if first else None
        value = _PART.sub(lambda m: values.get(key(m), m[0]), name)
    else:
        source = name if name in values else None
        value = values.get(name, name)
    return source, value.replace("`", "")


def parenthesized(row, first):
    # DeclarationFamily.operands accepts the opening delimiter after a space.
    return first < len(row) and row[first].text == "("


def target_start(row):
    return {"expand": 1, "instantiate": 1, "defaults": 2}.get(row[0].text, 0)


def argument_start(row):
    first = target_start(row) + 1
    while first < len(row) and row[first-1].end == row[first].start:
        if row[first].text not in ("{", "}") and not (
                row[first-1].text in ("{", "}") and row[first].text.isidentifier()):
            break
        first += 1
    return first


def _remove_range(src, row, col):
    # Keep operands and comments beside a retired local list or empty gap.
    start = next(i for i, t in enumerate(row) if t.column == col)
    i = next(i for i in range(start, len(row)) if row[i].text == "..")
    first, last = i, i
    if start < i and start+2 == len(row):
        first = start
    elif row[i-1].text == ",":
        first -= 1
    elif i+1 < len(row) and row[i+1].text == ",":
        last += 1
    for t in row[first:last+1]:
        pos = t.start
        while src.text[pos-1] in " \t":
            pos -= 1
        adjacent = last+1 < len(row) and row[last+1].start == t.end and row[last+1].text != ","
        src.replace(pos, t.end, " " if adjacent else "")


def _bindings(src):
    # Literal names can spell directives. Generated catalogs can use bindings.
    literal = None
    marked = None
    for line, row in src.rows.items():
        if (marker := src.template_private.get(line)) and marker[1]:
            _remove_range(src, row, marker[0])
        if marked:
            declaration, body, generated = marked
            body.append(row)
            if len(row) == 1 and row[0].text == "end" and row[0].column == declaration.column:
                indent_rows(src, declaration, body)
                marked = None
                continue
            if not generated:
                continue
        elif literal is not None and row[0].column > literal:
            continue
        elif line in src.code_blocks:
            explicit, generated = src.code_blocks[line]
            literal = None if generated or explicit else row[0].column
            if explicit:
                marked = row[0], [], generated
            elif row[-1].text == "=":
                start = row[-1].start
                while src.text[start-1] in " \t":
                    start -= 1
                src.replace(start, row[-1].end, "")
            continue
        else:
            literal = None
        head = [t.text for t in row[:2]]
        if head == ["static", "let"] and len(row) > 3:
            marker = 5 if row[2].text == "{" else 3
            if marker < len(row) and row[marker].text == "=":
                first, end = row[1].start, row[1].end
                src.replace(first, row[2].start if src.text[end:row[2].start].isspace() else end, "")
                src.replace(row[marker].start, row[marker].end, ":=")
