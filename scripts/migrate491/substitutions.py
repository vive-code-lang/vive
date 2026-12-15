"""Preserve symbolic member selections and use-site table captures."""
from collections import defaultdict
from dataclasses import dataclass, field
from functools import cache
from itertools import chain
import re

from . import columns, literals
from .names import quote_place
from .edits import all_spellings, fresh, indent
from .templates import NAME, expand_name


def _qualified(left):
    return left[-1:] == ["::"] or left == [":", ":"]


def _member(left, right):
    return (left[-1:] == ["."] or _qualified(left)
            or right[:1] == [":"] and right != [":", ":"])


def _members(tokens, roles=()):
    """Locate bare member and label tokens, including split :: qualifiers."""
    by_line = defaultdict(list)
    depth = 0
    for i, t in enumerate(tokens):
        if t.text == "(":
            depth += 1
        elif t.text == ")":
            depth -= 1
        if not t.text.isidentifier():
            continue
        left = [p.text for p in tokens[max(0, i - 2):i] if depth or p.line == t.line]
        if left and left[-1] in ("fn", "proc") and t.start not in roles:
            continue
        right = [p.text for p in tokens[i + 1:i + 3] if depth or p.line == t.line]
        if t.start in roles or _member(left, right):
            by_line[t.line].append(t)
    return by_line


def _replaced(t, changes):
    """Replay the draft edits forward until one consumes this whole token."""
    offset = t.column - 1
    for start, removed, inserted in reversed(changes):
        if offset >= start + removed:
            offset += inserted - removed
        elif offset >= start:
            return offset == start and removed == len(t.text)
    return False


def _static_rows(src):
    rows, defaults = {}, {}
    margin = offset = 0
    for line, row in src.rows.items():
        head = [t.text for t in row[:2]]
        if "fragment" in head or "family" in head:
            margin = row[0].column
            defaults = {a.text: b for a, sep, b in zip(row, row[1:], row[2:]) if sep.text == "="}
        elif row[0].column <= margin and head[0] != "]":
            defaults = {}
        if head == ["static", "expand"]:
            rows[line] = offset, [], defaults
        offset += len(row)
    return rows


def selectors(src):
    """Replay the effective collection input before following selected cells."""
    choices = defaultdict(set)
    for pos, (hole, (key, changed)) in src.trace("selector_binding"):
        choices[src.offset(*pos), hole].add((key, changed))
    selected, varying = {}, set()
    for (start, hole), reads in choices.items():
        if not any(changed for _, changed in reads):
            continue
        bindings = {key for key, _ in reads}
        if not src.text.startswith(hole, start):
            src.review(start, "pass the final collection to this selector at each invocation")
        elif len(bindings) > 1:
            varying.add(start)
        else:
            selected[start] = start + len(hole), bindings.pop()
    return selected, varying


def _late_names(src, expansions, choices):
    """Keep template operands that the draft expanded a second time in a static row."""
    ts = src.tokens
    for i, instances, defaults in expansions.values():
        bindings = {item for env in instances for item in env.items()}
        if not bindings:
            continue
        t = ts[i]
        split = next((j for j in range(i + 3, len(ts)) if ts[j].line == t.line
                      and (word := NAME.match(src.text, ts[j].start))
                      and all(expand_name(word[0], env)[1] == "in" for env in instances)), None)
        if split is None:
            src.review(t.start, "write the static expansion's separator as in")
            continue
        names = {b.text for b in ts[i + 2:split] if b.text.isidentifier()}
        end = next((j for j in range(split, len(ts)) if ts[j].column <= t.column), len(ts))
        body = {x.text for x in ts[split:end] if x.line != t.line}
        late = set()
        for formal, value in bindings:
            if formal not in body:
                continue
            late.update(n for n in names if "{" + n + "}" in value)
            arg = defaults.get(formal)
            if value in names and arg and arg.text == value:
                choices[arg.start].add(True)
                late.add(value)
        if not late:
            continue
        for j in range(i + 2, end):
            x = ts[j]
            if x.line == t.line and j > split:
                continue
            if x.text in late and ts[j - 1].text != "{" and x.start not in choices:
                choices[x.start].add(True)


def _expansions(src):
    for file, rows in src.origins.items():
        for i, row in enumerate(rows, 1):
            if (row[0] or file) == str(src.path):
                yield row, src.invocations.get((file, i), ())
    # Expanding a fragment removed the invocation row. Its arguments
    # may already contain member names selected by a static loop.
    for _, _, _, row in src.trace("fragment_read"):
        yield row, ()


def _origins(src):
    return (row for row, _ in _expansions(src))


def _segments(src, row, bound):
    """Separate operands, member labels and the pieces of joined names."""
    choices, _ = src.member_inputs
    stop = 0
    for i, t in enumerate(row):
        stop = bound.get(t.start, stop)
        if t.start < stop:
            continue
        if t.text != "{" or i + 2 >= len(row) or row[i + 2].text != "}":
            options = choices.get(t.start, ())
            if True in options:
                # A parenthesized selection can put the qualifier on
                # the preceding physical line.
                index = src.token_index[t.start]
                if t.text.isidentifier() and _qualified([p.text for p in src.tokens[max(0, index - 2):index]]):
                    yield t, True, ("member", ())
                elif False not in options:
                    yield t, True, (None, ())
            continue
        end = row[i + 2].end
        left, right = src.text[t.start - 1:t.start], src.text[end:end + 1]
        fixed = left.isalnum() or left == "_" or right.isalnum() or right == "_"
        neighbors = []
        if not fixed and left == "}" and i >= 3:
            neighbors.append(src.text[row[i - 3].start:t.start])
        if not fixed and right == "{" and i + 5 < len(row):
            neighbors.append(src.text[end:row[i + 5].end])
        member = _member([p.text for p in row[max(0, i - 2):i]], [p.text for p in row[i + 3:i + 5]])
        yield t._replace(text=src.text[t.start:end], end=end), member, ("saved" if fixed else None, tuple(neighbors))


def _save_inputs(src, head, last, roles, selected=False):
    # A singleton reads all its cells before binding the row. Save
    # earlier inputs by name and selected inputs by their source cell.
    for form in src.column_inputs:
        if len(form.get("cells", ())) != 1 or src.tokens[form["stop"] - 1] != last:
            continue
        header = src.tokens[form["head"]]
        # The draft cell inventory can split a joined label.
        if src.static_scopes[f"{src.path}:{header.line}"][2] != form["fields"]:
            continue
        if header == head and not form.get("extra"):
            for key, name in roles.items():
                columns.add(src, form, name, [key])
            return
        if selected and src.tokens[form["first"]] == head:
            for key, name in list(roles.items()):
                if item := columns.input_values(src, header, key):
                    if columns.add(src, form, name, item[1]) == name:
                        del roles[key]
            if not roles:
                return
    bind_row(src, head, last, roles)


def bind_row(src, head, last, roles):
    def save(render):
        block = render(head.start, last.end)
        keys, names = " ".join(roles), " ".join(roles.values())
        return f"static expand {names} in [{keys}]\n" + " " * (head.column - 1) + indent(block, "  ")

    src.replace(head.start, last.end, save)


def scope_end(src, row, indent):
    """The last token at or inside the binding's indentation."""
    end = src.index_at(row[-1].end)
    while end < len(src.tokens) and src.tokens[end].column >= indent:
        end += 1
    return src.tokens[end - 1]


def next_arm(src, row):
    """The end of this arm and its following else, if any."""
    column = row[0].column
    stop = scope_end(src, row, column + 1).end
    i = src.index_at(stop)
    if i < len(src.tokens):
        t = src.tokens[i]
        if t.column == column and t.text == "else":
            return stop, src.rows[t.line]
    return stop, ()


def chain_end(src, row):
    while row:
        stop, row = next_arm(src, row)
    return stop


def _code_label(role, label):
    # Tables already carry their qualifier. A quoted mask denotes a column.
    if role == "table" or role == "field" and label == "mask":
        return label
    return "`" + label + "`"


def _expanded_column(src, pos, file, line):
    """Follow the formal forward to the start of its substituted operand."""
    col = src.position(pos)[1] - 1
    for start, removed, inserted in reversed(src.origins[file][line - 1][2]):
        if start + removed <= col:
            col += inserted - removed
    return col


@dataclass(eq=False)
class RowExpression:
    """One occurrence of caller syntax, with checked selections at token offsets."""
    site: tuple[str, int]
    text: str
    columns: set[str] = field(default_factory=set)
    edits: dict[tuple[int, int], str] = field(default_factory=dict)
    targets: dict = field(default_factory=dict)

    def readings(self, src):
        # Import aliases are assigned after the draft's selections.
        caller = src.files[src.path_for(self.site[0])]
        for key, (_, value) in self.targets.items():
            if key[-1] == "table" and (owner := caller.hidden_catalogs.get(value)):
                value = next((alias for alias, ref in caller.catalog_aliases.items()
                              if ref == (value, owner)), value)
            yield key, value

    def render(self, src, pos, roles):
        file, line = self.site
        start = _expanded_column(src, pos, file, line)
        text, edits = self.text, self.edits.copy()
        for key, (span, _) in self.targets.items():
            if key in roles:
                edits[span] = roles[key]
        # Carry lexical edits through the argument's token origins.
        resolved = {i for first, last in edits for i in range(first, last)}
        for i in range(len(text)):
            if i in resolved:
                continue
            if at := src.arguments.get((file, line, start + i + 1)):
                _, (path, row, col) = at
                caller = src.files.get(path)
                if not caller:
                    continue
                index = caller.offset(row, col)
                if mark := caller.selector_marks.get(index):
                    size, value = mark
                    edits.setdefault((i, i + size), value)
                elif index in caller.split_selectors and text.startswith(": :", i):
                    edits[i, i + 3] = "::"
                elif text[i] == '"' and (token := caller.token_at(index)) and literals.byte_escape(token.text):
                    edits[i, i] = "b"
        for (first, last), value in sorted(edits.items(), reverse=True):
            text = text[:first] + value + text[last:]
        return text


def _row_expressions(reads):
    paths, labels, rebound = {}, defaultdict(lambda: defaultdict(set)), set()
    spellings = defaultdict(set)
    for term, use, rows, role, value, token, bound, origin in reads:
        route = use, tuple((tuple(site), i) for site, (i, _) in rows)
        if route not in paths:
            paths[route] = term, use, rows, "expression", RowExpression(use, token.string)
        # Declaration substitution can change the length of an
        # earlier name. Match these reads by their written position.
        key = (origin[:2], origin[2], role) if origin else ((), token.start(), role)
        if origin:
            spellings[key].add((token[0], bound is not None))
        paths[route][-1].targets[key] = token.span(), _code_label(role, value)
        if role == "table":
            if value.isidentifier():
                paths[route][-1].columns.add(value)
            bound = value
        if bound is not None:
            terms = labels[use][token.span(), role, token[0]]
            terms.add(value)
            if bound != value or "[" in token.string and len(terms) > 1:
                rebound.add(key)
    rebound.update(k for k, forms in spellings.items() if len(forms) > 1)
    for _, use, _, _, operand in paths.values():
        # A second row can read the name selected by the first. That
        # occurrence needs the actual value from each checked row.
        operand.targets = {k: v for k, v in operand.targets.items() if k in rebound or k[-1] == "table"}
        for (span, role, name), choices in labels[use].items():
            if len(choices) == 1:
                operand.edits[span] = _code_label(role, next(iter(choices)))
            else:
                operand.columns.add(name)
                operand.edits[span] = "{" + name + "}"
    return list(paths.values())


_SLOT = re.compile(r"\{(\w+)\}")


def _catalog_alias(scope, name, issuer, suffix):
    if issuer == str(scope.path):
        return name
    member = name, issuer
    for alias, ref in scope.catalog_aliases.items():
        if ref == member:
            return alias
    alias = name
    if name in scope.hidden_catalogs or scope.bindings["syntax"].get(name) != [issuer, name]:
        alias = fresh(all_spellings(scope.files.values()) | scope.catalog_aliases.keys(), name + suffix)
    scope.catalog_aliases[alias] = member
    return alias


def _table_operand(scope, name, supplier):
    site = scope.bindings["syntax"].get(name)
    if isinstance(site, list):
        issuer, _ = site
        # A caller can re-create a private variant's codes. The issuer's
        # own default can still use the variant and its table together.
        if issuer not in (str(scope.path), str(supplier)) and scope.bindings["variantTags"].get(name, ((), False))[1]:
            scope.hidden_catalogs.setdefault(name, issuer)
        if name in scope.bindings["pairedCodes"] and name not in scope.hidden_catalogs:
            return _catalog_alias(scope, name, issuer, "_fields")
    if issuer := scope.hidden_catalogs.get(name):
        return _catalog_alias(scope, name, issuer, "_fields")


def _column_name(scope, column):
    code = scope.bindings["pairedCodes"][column.owner]
    ref = scope.bindings["syntax"].get(column.worker)
    issuer = ref[0] if isinstance(ref, list) else code
    alias = _catalog_alias(scope, column.owner, issuer, "_codes" if issuer == code else "_table")
    return column.spelling(column.owner, alias)


def _enclosing_reads(uses):
    # The family can be fixed before an inner loop selects its members.
    # Draft rows run from innermost to outermost.
    for depth in range(max(len(rows) for _, _, rows, _, _ in uses)):
        enclosing = {}
        for term, site, rows, role, value in uses:
            rows = rows[-depth:] if depth else ()
            route = site, tuple((tuple(head), i) for head, (i, _) in rows)
            if route in enclosing and enclosing[route][-2:] != (role, value):
                break
            enclosing[route] = term, site, rows, role, value
        else:
            return list(enclosing.values())
    return uses


def row_codes(src, selectors=None):
    """Retain every checked use when a supplied code name also binds a column."""
    shadowed = set()
    # The reader selected this row. Passing the bare name instead can
    # expand a different input of the template that introduced it.
    for (line, col), ((file, _), (head, name)) in src.trace("ambient_selection"):
        args = src.origins[src.locate(file)][head - 1][4]
        if name in args:
            shadowed.add(src.offset(line, col))
    selected = set()
    reads, operands = defaultdict(list), defaultdict(list)
    paired = {str(s.path): s for s in src.files.values() if s.bindings["pairedCodes"]}
    # An enumeration reads the family. Keep each checked row, including
    # uses of the same input by callers without conflicting imports.
    chosen = src.trace("row_collection") if paired else ()
    aliases = {pos for pos, (site, (name, (_, product))) in chosen
               if not product and site[0] in paired and name in paired[site[0]].bindings["pairedCodes"]}
    collections = [(pos, (site, (rows, ("catalog", name, None))))
                   for pos, (site, (name, (_, product))) in chosen if pos in aliases and not product
                   for rows in src.type_rows.get((pos, site, name), [()])]
    for pos, (use, (rows, (role, value, at))) in chain(src.trace("row_code"), collections):
        term = NAME.match(src.text, pos)
        if pos in src.input_patterns or not term:
            continue
        key = term[0].strip("{}")
        slots = [key] if key.isidentifier() else _SLOT.findall(term[0])
        if not slots:
            continue
        path, index = src.locate(use[0]), use[1]
        origins = src.origins.get(path)
        env = origins[index - 1][4] if origins else {}
        calls = src.invocations.get((path, index))
        raw = env.get(term[0], env.get(key))
        actual = src.arguments.get((path, index, at + 1)) if at is not None else None
        written = None
        if actual:
            _, (file, line, col) = actual
            caller = src.files.get(file)
            written = caller and NAME.match(caller.text, caller.offset(line, col))
        alias = None
        if scope := paired.get(path):
            codes = scope.bindings["pairedCodes"]
            if role == "catalog" and value in codes:
                alias = _catalog_alias(scope, value, codes[value], "_codes")
                if alias != term[0] or src != scope:
                    aliases.add(pos)
            if role == "table" and selectors and not columns.dotted_read(src.text, pos):
                for column in selectors[src].indexed.get(pos, ()):
                    if column.worker == value and column.site == use and column.owner != value and column.owner in codes:
                        alias = _column_name(scope, column)
                        aliases.add(pos)
                        break
        if at is not None and raw and not NAME.fullmatch(raw):
            offset = at - _expanded_column(src, pos, path, index)
            if offset >= 0 and (token := NAME.match(raw, offset)):
                bound = next((v for _, (_, row) in rows for k, v in row if k == token[0]), None)
                if role == "table" and not alias and (scope := src.files.get(src.path_for(path))):
                    alias = _table_operand(scope, value, actual[1][0] if actual else src.path)
                if alias:
                    value = alias
                    selected.add(pos)
                    bound = token[0]
                elif role == "table":
                    if not selectors or not (value := selectors[src].worker(pos, value, use)):
                        continue
                    if written and bound:
                        # Keep the supplied column outside the helper's rows.
                        i = written.start()
                        caller.indexed_arguments[i].setdefault(use, selectors[caller].worker(i, token[0]) or token[0])
                scopes = [src.invocations.get((path, line)) for (line, _), _ in rows]
                origin = actual[1] if rows and actual and not any(scopes) else None
                operands[pos].append((term, (path, index), rows, role, value, token, bound, origin))
                if rows and role != "catalog" and written and written[0] != token[0]:
                    # A composed name already has its caller's
                    # scope unless a helper introduces another row.
                    if not origin and (role != "table" or value != token[0]):
                        selected.add(pos)
                    continue
                indexed = "[" in raw
                if (bound is not None and (calls in scopes or role != "catalog" or indexed)
                        or indexed and role == "catalog" and written and written[0] == value
                        and columns.caller_catalog(caller, path, value)):
                    selected.add(pos)
                continue
        if role == "table" and not alias:
            if paired and selectors and (column := selectors[src].worker(pos, value, use)):
                reads[pos].append((term, use, rows, role, column))
            continue
        reads[pos].append((term, use, rows, role, alias or value))
        if not rows or pos in shadowed:
            continue
        if written:
            slots.extend(_SLOT.findall(written[0]))
        names = {name for k in slots for name in (k, "{" + k + "}")}
        supplied = {env[k] for k in names if k in env}
        if not supplied:
            continue
        for (head, _), (_, bindings) in rows:
            # A forwarded name can also be a rename of the caller's
            # binder. Keep the checked label in either scope.
            caller = origins[head - 1][4]
            keys = names | supplied | {caller[k] for k in names if k in caller}
            if any(k in keys for k, _ in bindings):
                shadowed.add(pos)
                break
    # A forwarded label and its catalog can be selected by different rows.
    # Project the complete checked read when either spelling is shadowed.
    shadowed |= {pos for group in src.qualified_reads.values() if group & shadowed for pos in group}
    return ({pos: uses if pos in shadowed else _enclosing_reads(uses)
             for pos, uses in reads.items() if pos in shadowed or pos in aliases}
            | {pos: _row_expressions(data) for pos, data in operands.items() if pos in selected})


def eager_names(files, owner, rows, catalogs, capture):
    """The draft could assemble get_B before a static binding selected A for B."""
    headers = {site: row for src in files.values() for site, row in src.static_scopes.items()}
    if not headers:
        return
    # A whole selected name owns its holes as well.
    bound = {src: {start: end for start, end in src.bound_names} for src in files.values()}
    parts = {site: xs for site, (src, row) in rows.items() if (xs := list(_segments(src, row, bound[src])))}
    if not parts and not any(src.row_codes for src in files.values()):
        return

    # Declaration selectors have already run before statement
    # substitution. Keep only observed statement scopes.
    observed = defaultdict(dict)
    margin = {}
    for site, f in owner.items():
        src, row = rows[site]
        if row[0].line in src.template_lines:
            margin.setdefault(f, row[0].column)

    def project(site, env, calls):
        # An assignment at the outer indentation can bind later
        # statements in the caller, even through several expansions.
        name = expand_name(headers[site][2][0], env)[1]
        for (file, line), _ in calls:
            if rows[site][1][0].column != margin.get(owner.get(site)):
                break
            site = f"{file}:{line}"
            src, row = rows[site]
            if site not in headers:
                head = row[0]
                last = scope_end(src, row, head.column)
                if last.line == line:
                    continue
                headers[site] = observed[src][site] = head, last, []
            fields = headers[site][2]
            if name not in fields:
                fields.append(name)

    # A binder supplied as a code label or part of a joined name must
    # keep its spelling when the caller allocates private locals.
    binders = defaultdict(set)
    for at, (_, _, fields) in headers.items():
        if f := owner.get(at):
            binders[f].update(fields)
    for src in files.values():
        for line, name in src.trace("fragment_binder"):
            if f := owner.get(f"{src.path}:{line}"):
                binders[f].add(name)

    def preserve(site, calls, name):
        for at in (site, *(f"{file}:{line}" for (file, line), _ in calls)):
            f = owner.get(at)
            if f and name in binders[f] and name not in f.bound and name not in f.column_names:
                f.member(name, name, {})

    labels = {}
    deferred, reads = defaultdict(list), []
    for src in files.values():
        claimed = set()
        for pos, selected in src.row_codes.items():
            claimed.update(range(*selected[0][0].span()))
            site = f"{src.path}:{src.position(pos)[0]}"
            for _, (file, line), _, role, label in selected:
                for name in label.columns if role == "expression" else [label]:
                    preserve(site, src.invocations.get((src.locate(file), line), ()), name)
        for (_, line, changes, _, env), calls in _expansions(src):
            site = f"{src.path}:{line}"
            if site in headers:
                observed[src][site] = headers[site]
                if calls and any(t.text == ":=" for t in rows[site][1]):
                    project(site, env, calls)
                if any(v.startswith("{") for v in env.values()):
                    deferred[site].append((env, calls))
            if not env:
                continue
            for t, member, shape in parts.get(site, ()):
                if t.start in claimed:
                    continue
                role, value = expand_name(t.text, env)
                if shape[0] == "member":
                    role = t.text
                    value = env.get(role, role) if _replaced(t, changes) else role
                    reads.append((site, t, role, value, env, calls, member, shape))
                elif role in env and value.isidentifier() and _replaced(t, changes):
                    if shape[0] == "saved" and site in headers:
                        preserve(site, calls, value)
                    reads.append((site, t, role, env[role], env, calls, member, shape))
                elif member and t.text.isidentifier() and "{" + t.text + "}" in env:
                    labels[src, t] = site
    if not observed or not (reads or labels):
        return
    names = all_spellings(files.values())
    actuals = {f"{src.path}:{line}": dict(args) for src in files.values()
               for line, args in src.trace("template_actuals")}

    @cache
    def name_for(scope, role, kind):
        stem = role.strip("{}`").removeprefix("initial_")
        name = fresh(names, kind + "_" + stem)
        names.add(name)
        return name

    def path(site, role, env, calls, bare=False):
        yield (site, role), env, bare
        for i, ((file, line), _) in enumerate(calls):
            if site not in owner:
                break
            helper = owner[site]
            site = f"{file}:{line}"
            env = dict(calls[i + 1][1]) if i + 1 < len(calls) else {}
            if bare:
                # A bare code member follows its authored spelling
                # through each caller independently of the inputs.
                yield (site, role), env, True
                continue
            src = rows[site][0]
            args = actuals[site]
            # A declaration-family column has no fragment actual.
            if role not in args:
                break
            omitted = {k for k, (col, _) in args.items() if col is None}
            source, _ = helper.default_origin(role, omitted)
            col, term = args[source or role]
            if col and (m := NAME.match(src.text, src.offset(line, col))):
                term = m[0]
            # A literal default belongs to the helper even when an
            # enclosing fragment has a parameter with that spelling.
            role, value = expand_name(term or role, env if col or source else {})
            if role not in env:
                if value.isidentifier():
                    yield (site, value), env, True
                    # Save the spelling before a fragment that exports this
                    # binding. Wrapping its body would hide the selection.
                    for (file, line), _ in calls[i + 1:]:
                        yield (f"{file}:{line}", value), {}, True
                break
            yield (site, role), env, False

    @cache
    def enclosing(site):
        src, row = rows[site]
        return sorted((at for at, (head, last, _) in observed[src].items()
                       if head.line < row[0].line <= last.line or at == site and at in actuals),
                      key=lambda at: headers[at][0].line)

    def column(at, field, env):
        # An assignment from another fragment is already specialized.
        return field if at in actuals else expand_name(field, env)[1]

    def depths(route):
        # Inner binders shadow outer ones of the same exact spelling.
        levels = {}
        scopes = ((at, env, j) for j, ((site, _), env, _) in enumerate(route) for at in reversed(enclosing(site)))
        for depth, (at, env, j) in enumerate(scopes):
            for field in headers[at][2]:
                levels.setdefault(column(at, field, env), (depth, j, field, at))
        return levels

    decisions = defaultdict(set)
    for src in files.values():
        for pos, (symbol, read) in src.trace("substitutions"):
            if read is True:
                decisions[src, src.offset(*pos)].add(symbol)

    @cache
    def observed_codes():
        fields = defaultdict(dict)
        for src in files.values():
            for _, ((path, _), (scopes, _)) in src.trace("inner_operand"):
                path = src.locate(path)
                for (line, _), (i, env) in scopes:
                    origin, n, *_ = src.origins[path][line - 1]
                    fields[f"{origin or path}:{n}"][i, tuple(map(tuple, env))] = dict(env)
        return fields

    @cache
    def selected_codes(at, field, public=False):
        src = rows[at][0]
        if item := columns.input_values(src, headers[at][0], field):
            form, values = item
            if actual := observed_codes().get(at):
                values = [env.get(field, values[i]) for (i, _), env in actual.items()]
            # A selected code may name a sibling binder. Keep that
            # spelling when the fragment allocates private locals.
            if fragment := owner.get(at):
                names = set(values)
                if public:
                    names.add(field)
                for name in form["fields"]:
                    if (name in names and name.isidentifier() and name not in fragment.inputs
                            and name not in fragment.column_names):
                        fragment.bound.discard(name)
                        fragment.member(name, name, {})
            return form, values

    def project_member(root, levels, binding, route):
        depth, j, field, at = binding
        if (item := selected_codes(at, field)) and depth:
            form, values = item
            symbols = decisions[root[0], root[1].start]
            closer = [k for k in dict.fromkeys(values) if k in symbols and k in levels and levels[k][0] < depth]
            if closer:
                # A row selected only once can name an earlier column.
                # Do not select that spelling again at the invocation.
                targets = {k: "`" + k + "`" for k in values if k in levels and levels[k][0] >= depth}
                for name in closer:
                    _, index, inner, where = levels[name]
                    selected_codes(where, inner, inner == name)
                    if index == j and (target := project_member(root, levels, levels[name], route)):
                        targets[name] = target
                src, call = rows[route[j][0][0]]
                return catalogs.reselect(src, form, field, values, call, targets)

    saved, callers = defaultdict(dict), defaultdict(dict)
    supplied, uses, late = {}, {}, []
    # Writing a substituted member as {name} must not read an unrelated
    # braced formal when an inner column binds the bare spelling.
    active = {(src, t): site for (src, t), site in labels.items()
              if any(t.text in headers[at][2] for at in enclosing(site))}

    @cache
    def suite(site):
        # Wrap a complete suite, including continued expressions.
        src, row = rows[site]
        if scopes := enclosing(site):
            head, last, _ = headers[scopes[-1]]
            for form in src.column_inputs:
                if src.tokens[form["head"]] == head:
                    return src, src.tokens[form["first"]], last
            return src, next(t for t in src.tokens if t.line > head.line), last
        header = src.template_lines[row[0].line]
        body = [t for t in src.tokens if src.template_lines.get(t.line) == header]
        return src, body[0], body[-1]

    picks = defaultdict(dict)
    resolved = defaultdict(list)

    def connect(path, shape, node):
        for child, _, _ in reversed(path):
            child = (*child, shape)
            callers[child][node[0]] = node
            node = child
        return node

    workers = {(src, pos) for src in files.values() for pos, _ in src.trace("worker")}
    worker_prefixes = defaultdict(set)
    for site, t, role, value, env, calls, member, shape in reads:
        root = rows[site][0], t
        kind, neighbors = shape
        code = kind == "member"
        route = list(path(site, role, env, calls, code))
        compound = kind is not None or bool(neighbors)
        adjacent = [expand_name(k, env)[1] for k in neighbors]
        if code or adjacent and all(k.startswith("{") for k in adjacent):
            # In P{m}n the draft still read n as a bare word until
            # the neighboring hole closed. Earlier joins stay fixed.
            levels = depths(route)
            member = True
            if nearest := levels.get(value):
                depth, j, field, _ = nearest
                if code and (key := project_member(root, levels, nearest, route)):
                    resolved[root].append((route[:j + 1], shape, None, key))
                    continue
                others = (levels.get(k) or levels.get(k.strip("{}")) for k in adjacent)
                compound = any(binding and binding[0] > depth for binding in others)
                if not compound:
                    # Copy the bare column where it binds. Its supplied
                    # spelling may itself be another input in that scope.
                    (use, formal), outer, literal = route[j]
                    source = value
                    if code:
                        origin, _ = expand_name(field, outer)
                        if outer.get(origin) == value:
                            source = origin
                    elif not literal and outer.get(value, value) != value:
                        source = formal
                    block = suite(use)
                    key = name_for(block, source, "active")
                    picks[block][source] = "{" + key + "}"
                    end = j if value == formal else None
                    resolved[root].append((route, shape, end, key))
                    continue
            else:
                # A braced column alone did not select this bare piece.
                compound = "{" + value + "}" in levels
                if code and env.get(role) != value:
                    # This call kept the literal member despite its
                    # same-named input. Protect it inside the helper.
                    resolved[root].append((route, shape, None, "`" + value + "`"))
                    continue
        # Save the name before the first loop that could change it.
        # A caller can already be selecting it when the helper starts.
        for j in reversed(range(len(route))):
            node, env, literal = route[j]
            site, role = node
            src, _ = rows[site]
            key = value if code else role
            bare = key if literal else env[role]
            if compound:
                before = any(column(at, field, env).strip("{}") == bare
                             for at in enclosing(site) for field in headers[at][2])
            else:
                # A plain input had already lost its braces by the
                # time a separate literal {B} selected a column.
                wrapped = "{" + bare + "}"
                fields = (field for at in enclosing(site) for field in headers[at][2])
                before = (not literal and not role.startswith("{") and
                          wrapped not in env and bare not in env and wrapped in fields)
            if not before:
                continue
            if not compound and not member:
                provider, part = root
                if part.start not in provider.input_patterns:
                    provider.input_patterns.add(part.start)
                    provider.replace(part.start, part.end, part.text.strip("{}"))
                break
            at = enclosing(site)[0]
            key = role
            if literal and site in owner:
                parent = owner[site]
                key = parent.caller_columns.get(role) or parent.column_name(src, role)
                # The leading piece gives an assembled worker its scope.
                if (root[0], t.start) in workers and j + 1 < len(route):
                    use, *parents = [loc for (loc, _), _, _ in route[j+1:]]
                    worker_prefixes[parent, key, role, use].add(tuple(parents))
            node = (*node, shape)
            supplied[node] = saved[at][key] = name_for(at, role, "initial")
            uses[root] = connect(route[:j], shape, node)
            break
        else:
            if neighbors and not compound:
                late.append((root, route, shape))

    for (child, key, role, use), routes in worker_prefixes.items():
        value = role if () in routes else capture(rows[use][0], owner[use], role, routes)
        child.member(key, role, {use: value})

    # A shared bare selection can stay local. Distinct selections and
    # renamed inputs need an override at each original call.
    for root, bindings in resolved.items():
        local = root not in uses and all(end is not None and key == bindings[0][3]
                                         for _, _, end, key in bindings)
        for route, shape, end, key in bindings:
            if not local:
                end = len(route) - 1
            node = (route[end][0][0], key, None)
            supplied[node] = key
            uses[root] = connect(route[:end], shape, node)

    # When only some calls join this name early, the others still
    # supply the bare piece through the same sequence of callers.
    for root, route, shape in late:
        if root in uses and len(route) > 1:
            (site, role), _, _ = route[-1]
            node = (site, role, None)
            supplied[node] = role
            connect(route[:-1], shape, node)

    # Braced labels remain visible to generated defaults without
    # declaring extra inputs that only forward their own name.
    visible = {name for node, name in supplied.items() if node in callers}
    forwarded = {}
    for at, roles in saved.items():
        src = rows[at][0]
        head, last, _ = headers[at]
        sources = {}
        # A deferred input to the same loop still follows the selected column.
        for env, calls in deferred[at]:
            for role, name in roles.items():
                value = env.get(role, "")
                if not value.startswith("{"):
                    continue
                visible.add(name)
                forwarded[name] = name_for(owner[at], name, "saved")
                route = list(path(at, role, env, calls))
                for j, ((file, line), _) in enumerate(calls):
                    (site, original), _, _ = route[j]
                    caller = f"{file}:{line}"
                    child = owner[site]
                    via = j + 1 < len(route) and not route[j + 1][2]
                    arg = name_for(owner[caller], name, "saved") if via else value
                    child.member(name_for(child, name, "saved"), name, {caller: arg})
                    # A deferred hole may have no binding before this
                    # loop. Its unused column takes a plain symbol.
                    early = name_for(child, name, "input")
                    arg = name_for(owner[caller], name, "input") if via else "_"
                    child.member(early, original, {caller: arg})
                    if not j:
                        sources[role] = early
                    if not via:
                        break
        _save_inputs(src, head, last, {sources.get(k, k): "{" + v + "}" if v in visible else v
                                       for k, v in roles.items()})

    @cache
    def input_for(node, inherited=None):
        saved_input = supplied.get(node)
        if not callers[node]:
            return forwarded.get(saved_input, saved_input)
        site, role, (kind, neighbors) = node
        child = owner[site]
        fallback = saved_input or inherited
        # Some calls need the local selection and others supply an
        # earlier one. The latter override only the read of this name.
        given = {site: input_for(source, fallback) for site, source in callers[node].items()}
        key = fallback or role
        kind = kind or ("saved" if neighbors or fallback else "selected")
        scope = (child, neighbors) if neighbors else child
        if kind == "member":
            scope = child, tuple(sorted(given.items()))
        return child.member(name_for(scope, key, kind), key, given)

    for src, t in uses | active:
        key = input_for(uses[src, t]) if (src, t) in uses else t.text.strip("{}")
        if site := active.get((src, t)):
            # Copy the bare column before assembling a member that
            # would otherwise select an outer braced column.
            block = suite(site)
            alias = name_for(block, key, "active")
            picks[block].setdefault(key, alias)
            key = alias
        src.input_patterns.add(t.start)
        src.replace(t.start, t.end, "{" + key + "}")
    for block, selected in picks.items():
        _save_inputs(*block, selected, True)


def unpacked(src):
    """Keep fresh unpack destinations that shadow a generated binding."""
    ranges = defaultdict(list)
    for pos, row in src.trace("unpacked"):
        ranges[pos].append(row)
    if not ranges:
        return
    scopes = defaultdict(list)
    for _, line, _, _, bindings in _origins(src):
        scopes[line].append(bindings)
    for pos, variants in ranges.items():
        line, _ = src.position(pos)
        envs = scopes[line]
        keys = {k for env in envs for k, v in env.items() if k.strip("{}") != v}
        bound = {k.strip("{}") for k in keys}
        if not any(bound.intersection(new) for _, new in variants):
            continue
        choices = {tuple((k, f"`{k}`" if k in keys else quote_place(k)) for k in names)
                   for names, _ in variants}
        root = None
        if len(choices) > 1 and all(names == new for names, new in variants):
            words, end = [], pos
            for t in src.tokens:
                if t.line == line and t.start >= end:
                    name = NAME.match(src.text, t.start)
                    words.append(name[0] if name else t.text)
                    end = name.end() if name else t.end
            match words:
                case [op, name, ".."] | [op, "(", name, ",", "..", ")"]:
                    if all(expand_name(op, env)[1] == "unpack" for env in envs):
                        root = name
        yield pos, choices, root


def braced_input(row, i, names):
    """A braced argument and a bare read of its caller’s place can differ."""
    if i and row[i-1].text == "{":
        braced = "{" + row[i].text + "}"
        if braced in names:
            return braced


def _rename_formals(src, header, fragment):
    from .template_inputs import parameter_range

    _, end = parameter_range(src, header)
    private = {t.text: t.column for t in header[end+1:] if t.text in fragment.conflicts}
    columns = {key: col for row, (key, col) in src.trace("template_formal") if row == header[0].line} | private
    taken = src.spellings | fragment.inputs
    renamed = {}
    for key in sorted(fragment.conflicts):
        if key in columns:
            name = fresh(taken, key.strip("{}") + ("_local" if key in private else "_arg"))
            renamed[key] = "{" + name + "}" if key.startswith("{") else name
        else:
            src.review(header[0].start, f"pass the caller's place {key} as a separate input")
    # In n=n the default reads the caller. Later defaults can use the argument.
    literal = set(_members(header)[header[0].line])
    current = 0
    for i, t in enumerate(header):
        if t.column in columns.values():
            current = t.column
        key = braced_input(header, i, renamed) or t.text
        if key not in renamed:
            continue
        declared = columns[key]
        refers = current > declared and t not in literal and t.start not in src.member_labels
        column = t.column if key == t.text else header[i-1].column
        if column == declared or refers:
            src.replace(t.start, t.end, renamed[key].strip("{}"))
    return renamed


def selected_labels(src):
    """Keep the selected worker labels and code names of each checked row."""
    choices, _ = src.member_inputs
    labels = defaultdict(list)
    cells = set(src.trace("worker_cell"))
    for pos, (owner, (rows, label)) in src.trace("worker_label"):
        if pos not in src.input_patterns and (rows or pos in src.caller_labels):
            labels[pos].append((owner, rows, label))
    for pos, uses in labels.items():
        if not (name := NAME.match(src.text, pos)):
            continue
        # A caller can supply the column that selects an otherwise literal name.
        options = choices.get(pos, ())
        if (pos, name[0]) in cells:
            actual = {label for _, _, label in uses}
            if name[0] in actual and len(actual) > 1:
                options = {False, True}
        if False in options and (True in options or name[0].startswith("{")):
            for owner, rows, label in uses:
                yield name, owner, rows, True, label
    for pos, reads in src.row_codes.items():
        if pos not in src.input_patterns:
            for name, owner, rows, role, label in reads:
                value = label if role == "expression" else _code_label(role, label)
                yield name, owner, rows, role not in ("expression", "catalog", "table"), value


def rename_inputs(src, columns):
    """A selected column owns its binder and reads even when its formal is renamed."""
    selected = set()
    for at, end, name in columns:
        src.replace(at, end, name)
        selected.add(at)
    if not src.renamed_formals:
        return
    for span, _, _ in src.inner_cells:
        selected.update(range(*span))
    for _, line, edits, _, bindings in _origins(src):
        aliases = src.renamed_formals.get(src.template_lines.get(line))
        if not aliases:
            continue
        row = src.rows[line]
        for i, t in enumerate(row):
            key = braced_input(row, i, aliases) or t.text
            if key not in aliases or key not in bindings or t.start in selected:
                continue
            if _replaced(t, edits) or i and row[i-1].text == "{":
                src.replace(t.start, t.end, aliases[key].strip("{}"))


def separate_inputs(files, fragments, rows, gaps):
    """Keep the caller's place name on implicit calls. Rename the conflicting binder."""
    providers = defaultdict(set)
    for site, fragment in fragments.items():
        conflict = {k for k in fragment.inputs if "{" + k + "}" in fragment.bound}
        fragment.conflicts.update("{" + k + "}" for k in conflict)
        fragment.syntax.update(conflict & fragment.supplied_columns)
        if not fragment.conflicts:
            continue
        src, row = rows[site]
        aliases = _rename_formals(src, row, fragment)
        src.renamed_formals[row[0].line] = aliases
        for call in fragment.callers:
            providers[call].update(aliases)
    if not any(src.renamed_formals for src in files.values()):
        return
    # A range that supplied the old formal still passes that argument,
    # even if the surrounding template renamed its own input too.
    for src in files.values():
        for line, col, paren, required, optional in src.trace("template_ranges"):
            site = f"{src.path}:{line}"
            enclosing = src.renamed_formals.get(src.template_lines.get(line), {})
            keys = required + optional
            if set(keys) & (providers[site] | enclosing.keys()):
                sep = ", " if paren else " "
                supplied = src.worker_roles.forwarded.get(line, {}) | enclosing
                src.forwarded_heads[src.offset(line, col)] = sep.join(supplied.get(k, k) for k in keys)
                gaps.pop(site, None)


@dataclass
class WorkerRoles:
    reads: set = field(default_factory=set)
    forwarded: dict = field(default_factory=lambda: defaultdict(dict))
    grants: dict = field(default_factory=lambda: defaultdict(dict))
    owned: dict = field(default_factory=lambda: defaultdict(set))
    fallback: dict = field(default_factory=lambda: defaultdict(set))


def worker_roles(src):
    """Recover the scope of each operand read or forwarded inside a local function."""
    result = WorkerRoles()
    roles = result.reads
    roles.update(pos for pos, _ in src.trace("worker_label"))
    roles.update(at for at, (_, (name, (slot, field))) in src.trace("worker_open")
                 if name == field and field != slot)
    reads = src.trace("worker_reads")
    if not reads:
        return result

    checked, places, implicit = defaultdict(set), defaultdict(set), defaultdict(set)
    actual = {}
    for owner in src.files.values():
        for kind in ("selected_member_shadows", "place_write"):
            for pos, (site, name) in owner.trace(kind):
                checked[site].add(name)
                places[site, owner.path, pos].add(name)
        for _, (site, names) in owner.trace("expanded_roles"):
            implicit[site].update(names)
        for line, args in owner.trace("template_actuals"):
            for key, (col, _) in args:
                if col is not None:
                    actual[owner.path, line, key] = owner.token_at(owner.offset(line, col))

    cells = {src.tokens[i].start for form in src.column_inputs for row in form.get("cells", ())
             for i, j in row if i == j}
    dynamic = defaultdict(set)
    for pos, (site, (_, name)) in src.trace("worker_label"):
        if (token := src.token_at(pos)) and name != token.text:
            dynamic[tuple(site)].add(name)

    @cache
    def inner(at, line):
        return {key for row in src.column_inputs if at < src.tokens[row["head"]].start
                and src.tokens[row["first"]].line <= line <= src.tokens[row["stop"]-1].line
                for key in row["fields"]}

    labels = roles.copy()
    common = {}
    blocks = {pos for pos, _ in src.trace("worker_block")}
    for at, (site, (names, sites)) in reads:
        file, head = site
        names = set(names)
        fixed = names - dynamic[site]
        common.setdefault(site, names.copy()).intersection_update(names)
        outer = src.invocations.get(site, [])
        inputs = dict(outer[0][1]) if outer else {}
        # The closing delimiter survives layout. Earlier rows can have
        # supplied a static condition, binding or selector with no tokens left.
        inside = range(head + 1, sites[-1][0]) if at in blocks else ()
        lines = set(inside).union(i for i, _ in sites)
        used = {name for line in lines for name in checked.get((file, line), ())}
        for line in sorted(lines):
            here = file, line
            calls = src.invocations.get(here, [])
            depth = len(calls) - len(outer)
            if depth > 0 and calls[depth:] == outer:
                # The first expansion inside the worker consumed this row.
                (caller, original), supplied = calls[depth - 1]
                path = src.path_for(caller)
            elif calls == outer:
                path, original, _ = src.authored(file, line, 1)
                supplied = None
            else:
                continue
            if path != src.path:
                continue
            row = src.rows.get(original, ())
            if supplied is not None or line in inside:
                roles.update(t.start for t in row if t.text in names)
            grants = result.grants[original].setdefault(site, {})
            if supplied is not None:
                active = names & (checked[here] | implicit[here])
                result.owned[here].update(active)
                for key, value in supplied:
                    token = actual.get((src.path, original, key))
                    arg = token.text if token and token.text.isidentifier() else key
                    if inputs.get(arg) != value:
                        continue
                    if key in names and arg == key:
                        result.forwarded[original][key] = "{" + key + "}"
                    if not token or value not in active & fixed:
                        continue
                    # A checked .. can use a worker slot even if an explicit
                    # operand of the same name follows an inner column.
                    (caller, call), _ = outer[0]
                    origin = src.path_for(caller)
                    source = actual.get((origin, call, arg))
                    selected = places.get((here, origin, source.start)) if source else None
                    if key not in implicit[here] and (arg in inner(at, original) or
                                                      selected and selected != {value}):
                        continue
                    if src.text.startswith("..", token.start):
                        result.forwarded[original][key] = "{" + key + "}"
                    elif token.text != arg:
                        continue
                    grants[token.start, arg] = value
            else:
                for t in row:
                    value = inputs.get(t.text)
                    if t.start in labels or value not in fixed or t.text in inner(at, original):
                        continue
                    if (t.start in cells and value in used) or places.get((here, path, t.start)) == {value}:
                        grants[t.start, t.text] = value
        for line, col in sites:
            path, line, col = src.authored(file, line, col)
            if path == src.path:
                pos = src.offset(line, col)
                if (token := src.token_at(pos)) and token.text in names:
                    roles.add(pos)
    # When one generated signature omits a slot, its read still needs
    # the caller's place even if another signature uses the same name.
    for line, sites in result.grants.items():
        for site, grants in sites.items():
            if missing := set(grants.values()) - common[site]:
                result.fallback[line].update(missing)
    return result


def member_inputs(src):
    members = _members(src.tokens, src.worker_roles.reads | {pos for pos, _ in src.trace("worker_cell")})
    choices = defaultdict(set)
    captures = defaultdict(set)
    expansions = _static_rows(src)
    # A fragment may supply a worker name before a static row reads
    # its label. The row decides how to bind that particular name.
    labels = {pos for pos, _ in src.trace("worker_label")}
    static = {(src.offset(*pos), name) for pos, (name, _) in src.trace("substitutions")}
    for _, line, changes, declared, bindings in _origins(src):
        if line in expansions:
            expansions[line][1].append(bindings)
        for t in members.get(line, ()):
            if t.start in labels and (t.start, bindings.get(t.text)) in static:
                continue
            if t.text in bindings and not declared.get(t.text):
                choices[t.start].add(_replaced(t, changes))

    for pos, (name, decision) in src.trace("substitutions"):
        start = src.offset(*pos)
        if isinstance(decision, list):
            captures[start].add((name, tuple(map(tuple, decision))))
        else:
            choices[start].add(decision)

    _late_names(src, expansions, choices)
    return choices, captures


def _supplied_binders(src):
    """A complete draft hole could supply the bare name bound by a static row."""
    ts = src.tokens
    heads = {i for form in src.selectors
             for i in range(form["head"] + 2, form["selector"])
             if i == form["head"] + 2 or ts[i - 1].text in ("(", ",")}
    heads.update(i + 1 for i in range(len(ts) - 4)
                 if ts[i].text == "static" and ts[i + 4].text == ":=")
    by_line = defaultdict(list)
    # A composed template binder can hide the row from the column reader.
    for t in src.template_binders | {ts[i] for i in heads}:
        if t.text != "{" or t.start in src.input_patterns:
            continue
        name = NAME.match(src.text, t.start)
        if name and name[0].endswith("}") and name[0][1:-1].isidentifier():
            by_line[t.line].append(t._replace(text=name[0], end=name.end()))
    if not by_line:
        return
    choices = defaultdict(set)
    for _, line, changes, _, bindings in _origins(src):
        for t in by_line.get(line, ()):
            if t.text[1:-1] in bindings:
                choices[t].add(t.text not in bindings and _replaced(t, changes))
    for t, uses in choices.items():
        if uses == {True}:
            src.replace(t.start, t.start + 1, "")
            src.replace(t.end - 1, t.end, "")


def rewrite(src):
    _supplied_binders(src)
    choices, captures = src.member_inputs
    worker_cells = set(src.trace("worker_cell"))
    for t in src.tokens:
        if (t.start, t.text) in worker_cells:
            choices[t.start].add(True)
        if t.start in src.input_patterns:
            continue  # The caller now supplies this complete input pattern.
        if t.start in src.varying_selectors:
            src.review(t.start, "pass the final collection to this selector at each invocation")
        if t.start in src.selector_inputs:
            end, key = src.selector_inputs[t.start]
            src.replace(t.start, end, key)
        options = choices.get(t.start)
        if options and True in options and t.text.isidentifier():
            if False in options:
                src.review(t.start, "this member is literal in some rows and substituted in others")
            else:
                src.replace(t.start, t.end, lambda render, t=t: "{" + render(t.start, t.end) + "}")
        if t.start in captures:
            options = captures[t.start]
            name, rows = next(iter(options))
            if len(options) != 1 or name != t.text:
                src.review(t.start, "specialize this table selector with its captured bindings")
            else:
                src.static_lists.setdefault(t.start, rows)
        if t.start in src.static_lists:
            literal = "[" + ", ".join(" ".join(row) for row in src.static_lists[t.start]) + "]"
            src.replace(t.start, t.end, literal)
