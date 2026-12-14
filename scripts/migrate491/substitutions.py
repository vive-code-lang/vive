"""Preserve symbolic member selections and use-site table captures."""
from collections import defaultdict
from functools import cache
from itertools import groupby

from .names import quote_place
from .edits import fresh, indent
from .templates import NAME, expand_name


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
        if (t.start in roles or left[-1:] in (["."], ["::"]) or left == [":", ":"]
                or right[:1] == [":"] and right != [":", ":"]):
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


def _static_rows(tokens):
    rows, defaults = {}, {}
    margin = offset = 0
    for line, group in groupby(tokens, key=lambda t: t.line):
        row = list(group)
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


def _segments(src, row):
    for i, t in enumerate(row[:-2]):
        if t.text != "{" or row[i + 2].text != "}":
            continue
        end = row[i + 2].end
        left, right = src.text[t.start - 1:t.start], src.text[end:end + 1]
        if left.isalnum() or left in ("_", "}") or right.isalnum() or right in ("_", "{"):
            yield t._replace(text=src.text[t.start:end], end=end)


def _save_inputs(src, head, last, roles):
    def save(render):
        block = render(head.start, last.end)
        # Two inputs can both name the same deferred column. Bind them
        # one at a time so no single header declares the column twice.
        for key, name in roles.items():
            block = f"static for {name} in [{key}]\n" + " " * (head.column - 1) + indent(block, "  ")
        return block

    src.replace(head.start, last.end, save)


def eager_names(files, owner, rows):
    """The draft could assemble get_B before a loop selected A for B."""
    headers = {f"{src.path}:{t.line}": (t, src.tokens[f["stop"] - 1], f["fields"])
               for src in files.values() for f in src.column_inputs
               for t in [src.tokens[f["head"]]]}
    if not headers:
        return
    parts = {site: xs for site, row in rows.items() if (xs := list(_segments(*row)))}
    if not parts:
        return

    loops, deferred, reads = defaultdict(dict), defaultdict(list), []
    for src in files.values():
        for (_, line, changes, _, env), calls in _expansions(src):
            if not env:
                continue
            site = f"{src.path}:{line}"
            if site in headers:
                loops[src][site] = headers[site]
                if any(v.startswith("{") for v in env.values()):
                    deferred[site].append((env, calls))
            for t in parts.get(site, ()):
                role, value = expand_name(t.text, env)
                if role in env and value.isidentifier() and _replaced(t, changes):
                    reads.append((site, t, role, env, calls))
    if not loops or not reads:
        return
    names = {t.text for src in files.values() for t in src.tokens}
    actuals = {f"{src.path}:{line}": dict(args) for src in files.values()
               for line, args in src.trace("template_actuals")}

    @cache
    def initial(scope, role):
        name = fresh(names, "initial_" + role.strip("{}`"))
        names.add(name)
        return name

    saved, uses = defaultdict(dict), {}
    for site, t, role, env, calls in reads:
        root = rows[site][0], t
        trail = []
        while True:
            src, row = rows[site]
            enclosing = [at for at, (head, last, _) in loops[src].items()
                         if head.line < row[0].line <= last.line]
            if any(expand_name(field, env)[1].strip("{}") == env[role]
                   for at in enclosing for field in headers[at][2]):
                # Save the input before the outermost statement loop.
                at = min(enclosing, key=lambda at: headers[at][0].line)
                name = saved[at][role] = initial(at, role)
                for child, key, caller in reversed(trail):
                    name = child.member(initial(child, key), key, {caller: name})
                uses[root] = name
                break
            if len(calls) < 2 or site not in owner:
                break
            (path, line), _ = calls[0]
            caller = f"{path}:{line}"
            trail.append((owner[site], role, caller))
            col, term = actuals[caller][role]
            provider = rows[caller][0]
            if col and (m := NAME.match(provider.text, provider.offset(line, col))):
                term = m[0]
            site, env, calls = caller, dict(calls[1][1]), calls[1:]
            role, value = expand_name(term or role, env)
            if role not in env:
                if not value.isidentifier():
                    break
                # A written literal belongs to this caller.
                role = value
                env[role] = value
                calls = ()

    for (src, t), name in uses.items():
        src.replace(t.start, t.end, "{" + name + "}")
    for at, roles in saved.items():
        src = rows[at][0]
        head, last, _ = headers[at]
        _save_inputs(src, head, last, roles)
        # A deferred input to the same loop still follows the selected column.
        for env, calls in deferred[at]:
            for role, name in roles.items():
                value = env.get(role, "")
                if not value.startswith("{"):
                    continue
                site = at
                for j, ((path, line), _) in enumerate(calls):
                    caller = f"{path}:{line}"
                    via = j + 1 < len(calls) and value in dict(calls[j + 1][1]).values()
                    owner[site].member(name, name, {caller: name if via else value})
                    if not via:
                        break
                    site = caller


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


def _rename_formals(src, header, fragment):
    columns = {key: col for row, (key, col) in src.trace("template_formal") if row == header[0].line}
    taken = {t.text for t in src.tokens} | fragment.inputs
    renamed = {}
    for key in sorted(fragment.conflicts):
        if key in columns:
            renamed[key] = fresh(taken, key + "_arg")
        else:
            src.review(header[0].start, f"pass the caller's place {key} as a separate input")
    # In n=n the default reads the caller. Later defaults can use the argument.
    literal = set(_members(header)[header[0].line])
    current = 0
    for t in header:
        if t.column in columns.values():
            current = t.column
        if t.text not in renamed:
            continue
        declared = columns[t.text]
        refers = current > declared and t not in literal and t.start not in src.member_labels
        if t.column == declared or refers:
            src.replace(t.start, t.end, renamed[t.text])
    return renamed


def selected_labels(src):
    # A numeric cell can leave a worker label literal while another
    # row supplies its name. Preserve each checked signature.
    choices, _ = src.member_inputs
    for pos, (owner, (rows, label)) in src.trace("worker_label"):
        if not rows or pos in src.input_patterns or not (name := NAME.match(src.text, pos)):
            continue
        options = choices.get(pos, ())
        if False in options and (True in options or name[0].startswith("{")):
            yield name, owner, rows, label


def separate_inputs(files, fragments, rows, gaps):
    """Keep the caller's place name on implicit calls. Rename the bound argument."""
    renamed, providers = defaultdict(dict), defaultdict(set)
    for site, fragment in fragments.items():
        if not fragment.conflicts:
            continue
        src, row = rows[site]
        aliases = _rename_formals(src, row, fragment)
        renamed[src][row[0].line] = aliases
        for call in fragment.callers:
            providers[call].update(aliases)
    if not renamed:
        return
    for src, headers in renamed.items():
        src.renamed_formals = headers
        selected = {name.start() + int(name[0].startswith("{")) for name, *_ in selected_labels(src)}
        for _, line, edits, _, bindings in _origins(src):
            aliases = headers.get(src.template_lines.get(line))
            if not aliases:
                continue
            row = rows[f"{src.path}:{line}"][1]
            for i, t in enumerate(row):
                if t.text not in aliases or t.text not in bindings or t.start in selected:
                    continue
                if _replaced(t, edits) or i and row[i-1].text == "{":
                    src.replace(t.start, t.end, aliases[t.text])
    # A range that supplied the old formal still passes that argument,
    # even if the surrounding template renamed its own input too.
    for src in files.values():
        for line, col, paren, required, optional in src.trace("template_ranges"):
            site = f"{src.path}:{line}"
            enclosing = renamed.get(src, {}).get(src.template_lines.get(line), {})
            keys = required + optional
            if set(keys) & (providers[site] | enclosing.keys()):
                sep = ", " if paren else " "
                src.forwarded_heads[src.offset(line, col)] = sep.join(enclosing.get(k, k) for k in keys)
                gaps.pop(site, None)


def _worker_roles(src):
    """A template could replace a body read while keeping the input literal."""
    roles = {pos for pos, _ in src.trace("worker_label")}
    reads = src.trace("worker_reads")
    if not reads:
        return roles
    words = {t.start: t.text for t in src.tokens}
    for _, (file, (names, sites)) in reads:
        names = set(names)
        for line, col in sites:
            path, line, col = src.authored(file, line, col)
            if path == src.path:
                pos = src.offset(line, col)
                if words.get(pos) in names:
                    roles.add(pos)
    return roles


def member_inputs(src):
    members = _members(src.tokens, _worker_roles(src) | {pos for pos, _ in src.trace("worker_cell")})
    choices = defaultdict(set)
    captures = defaultdict(set)
    expansions = _static_rows(src.tokens)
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
