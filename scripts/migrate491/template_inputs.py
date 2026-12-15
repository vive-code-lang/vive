"""Supply the inputs of migrated template headers and their checked uses."""
from bisect import bisect_right
from collections import defaultdict
from dataclasses import dataclass, field
from functools import cached_property
import re

from .draft import Draft, Token
from .edits import all_spellings, fresh
from .templates import argument_start, parenthesized, target_start


def trailing_blocks(files, calls):
    """Keep draft continuations in their original branch or loop."""
    fragments, targets = {}, defaultdict(set)
    for path, src in files.items():
        bodies = defaultdict(list)
        for line, header in src.template_lines.items():
            bodies[header].append(src.rows[line])
        for header, body in bodies.items():
            key = path, header
            if key not in calls:
                continue
            labels = [t.text for t in src.rows[header]]
            if "fragment" not in labels or "asm" in labels:
                continue
            if any("".join(t.text for t in row) == "..body" for row in body):
                continue
            fragments[key] = body[0][0].column, (path, body[-1][0].line)
            for site, _ in calls[key]:
                targets[site].add(key)
        for line in src.required_sdk_blocks:
            targets.setdefault((path, line), set())

    # Keep a trailing comment on its statement, even across a newline.
    ending = re.compile(r"(?:[ \t]*/\*.*?\*/)*[^\r\n]*", re.DOTALL)

    def append(site, column, text):
        path, line = site
        src = files[path]
        pos = ending.match(src.text, src.rows[line][-1].end).end()
        newline = "\r\n" if src.text.startswith("\r\n", pos) else "\n"
        src.replace(pos, pos, newline + " " * (column - 1) + text)

    supplied = {}
    for path, line in targets:
        src = files[path]
        i = bisect_right(src.tokens, line, key=lambda t: t.line)
        if i < len(src.tokens):
            inset = src.tokens[i].column - src.rows[line][0].column
            if inset > 0:
                supplied[path, line] = inset

    # A new splice after a terminal expansion can supply its block in turn.
    required = {}
    pending = sorted(supplied)
    while pending:
        site = pending.pop()
        for key in sorted(targets[site]):
            base, last = fragments[key]
            column = base + supplied[site]
            src = files[key[0]]
            if key in required:
                if required[key] != column:
                    src.review(src.offset(key[1]), "The callers supplied blocks at different depths. "
                               "Choose where ..body runs and align the callers before migrating.")
                continue
            required[key] = column
            append(last, column, "..body")
            inset = column - src.rows[last[1]][0].column
            if inset > 0 and last in targets:
                supplied[last] = inset
                pending.append(last)

    for site, keys in targets.items():
        src = files[site[0]]
        if site not in supplied and (site[1] in src.required_sdk_blocks or keys & required.keys()):
            append(site, src.rows[site[1]][0].column + 2, "let _:word")


def parameter_range(src, row):
    first = next(i for i, t in enumerate(row) if t.text in ("fragment", "family")) + 2
    if marker := src.template_private.get(row[0].line):
        return first, next(i for i, t in enumerate(row) if t.column == marker[0])
    return first, len(row)


def insert_inputs(src, row, first, values, front, before=None):
    parens = parenthesized(row, first)
    if before is not None:
        pos = src.offset(row[0].line, before)
        prefix, separator, suffix = ("", ", ", ", ") if parens else ("", " ", " ")
        front = True
    elif parens:
        gap = ", " if len(row) > first + 2 else ""
        pos = row[first].end if front or not gap else row[-1].start
        prefix, separator, suffix = ("", ", ", gap) if front else (gap, ", ", "")
    else:
        pos = row[first-1].end if front else row[-1].end
        prefix, separator, suffix = " ", " ", ""
    # Captures and numeric types can supply inputs to the same empty call.
    left, right = src.added_inputs.setdefault(pos, ([], []))
    if not (left or right):
        def render(_):
            inputs = (v() if callable(v) else v for v in left + right)
            return prefix + separator.join(inputs) + suffix
        src.replace(pos, pos, render, order=-2 if front else 1)
    (left if front else right).extend(values)


@dataclass
class SharedExpansion:
    """A call to a fragment also selected through a shared expansion."""
    caller: Draft
    args: list[Token]
    gap: int | None
    wrappers: dict
    names: dict = field(default_factory=dict)
    targets: list = field(default_factory=list)
    widths: list = field(default_factory=list)

    @property
    def site(self):
        return self.caller.path, self.args[0].line

    @cached_property
    def selections(self):
        """Which fragment did each use of the enclosing template run?"""
        src = self.caller
        site = [str(src.path), self.args[0].line]
        selected = defaultdict(set)
        for (file, line), stack in src.invocations.items():
            for i, (call, _) in enumerate(stack[:-1]):
                if call != site:
                    continue
                owner, row = stack[i-1][0] if i else src.origins[file][line-1][:2]
                template = src.files.get(src.path_for(owner or file))
                if template and row in template.template_lines:
                    (path, pos), args = stack[i+1]
                    caller = (src.path_for(path), pos), tuple(sorted(dict(args).items()))
                    selected[caller].add((template.path, template.template_lines[row]))
        return selected

    def forward(self):
        if not self.gap and not any(extra for _, _, extra in self.targets):
            return
        choices, ranges = {}, set()
        ambiguous = False
        for plan, values, extra in self.targets:
            prefix = values[:len(plan.required)]
            tail = [v for v in values[len(plan.required):] if v is not None]
            actual = [value for _, value in extra]
            args = tuple(prefix + actual + tail)
            for name in self.names.get((plan.name, str(plan.source.path)), [(self.caller.path, plan.name)]):
                if choices.setdefault(name, args) != args:
                    ambiguous = True
            same = next((i for i, (name, value) in enumerate(extra) if name != value), len(extra))
            # After .., positional overrides address the last parameters.
            # A partial override must stay beside its original parameter.
            after = actual[same:] + tail
            if after and None in values:
                ranges.add(None)
            else:
                while prefix and prefix[-1] == plan.required[len(prefix)-1]:
                    if prefix[-1].startswith("{"):
                        break
                    prefix.pop()
                ranges.add(tuple(prefix + [".."] + after))
        if len(self.targets) > 1 and len(ranges) == 1 and None not in ranges:
            self.invoke(ranges.pop())
        elif ambiguous:
            self.caller.review(self.args[0].start, "Distinguish these callbacks when passing their defaults")
        elif len(set(choices.values())) == 1:
            self.invoke(next(iter(choices.values())))
        else:
            self.dispatch(choices)

    def dispatch(self, choices):
        # Pass the written operands first. Each private fragment binds only
        # the names its selected header needs. Carry the callee too, so its
        # declaration is still resolved in the module that supplied it.
        shared = {(self.caller.path, k): v for (_, k), v in choices.items()}
        by_scope = any(shared[self.caller.path, k] != v for (_, k), v in choices.items())
        if not by_scope:
            choices = shared
        fields = sorted({k for xs in choices.values() for k in xs if isinstance(k, int)})
        used = {s for xs in choices.values() for s in xs if isinstance(s, str)}
        # The draft could forward {n} and n as distinct operands.
        fields.extend(sorted(s for s in used if s.startswith("{")))
        selected = fresh(used, "callee")
        operands = {col: fresh(used, f"arg{i+1}") for i, col in enumerate(fields)}
        layout = tuple((name, tuple(operands.get(k, k) for k in values))
                       for name, values in sorted(choices.items()))
        if layout not in self.wrappers:
            taken = all_spellings(self.caller.files.values())
            taken.update(pattern.format(k) for previous, pattern in self.wrappers.items()
                         for (_, k), _ in previous)
            # A literal prefix selects a helper here. If two callers supply
            # different declarations under one name, a suffix keeps each
            # helper in the lexical scope of the supplied name.
            while True:
                stem = fresh(taken, "Call")
                pattern = "{}" + stem if by_scope else stem + "{}"
                if all(pattern.format(k) not in taken for _, k in choices):
                    break
            self.wrappers[layout] = pattern
            for (path, name), values in layout:
                owner = self.caller.files[path]
                begin = owner.offset(owner.tokens[0].line)
                names = dict.fromkeys([selected, *operands.values(), *values])
                args = ", ".join("syntax " + key for key in names)
                owner.replace(begin, begin,
                    f"fragment {pattern.format(name)}({args})\n  expand {selected}({', '.join(values)})\n\n",
                    order=-4)
        self.invoke(fields, self.wrappers[layout])

    def invoke(self, fields, pattern=None):
        src, row = self.caller, self.args
        first = argument_start(row)
        grouped = parenthesized(row, first)
        start = row[first].end if grouped else row[first-1].end
        stop = row[-1].start if grouped else row[-1].end
        tokens = [t for t in row if start <= t.start < stop]
        starts = {k for k in fields if isinstance(k, int)}
        spans = {}
        end = stop
        for t in reversed(tokens):
            if t.column == self.gap:
                src.forwarded_heads[t.start] = ".."
                end = t.start
            if t.column in starts:
                spans[t.column] = t.start, end
                end = t.start

        target = row[target_start(row)]

        def text(render):
            values = [render(*spans[k]).rstrip().removesuffix(",").rstrip() if isinstance(k, int) else k
                      for k in fields]
            if pattern:
                name = render(target.start, row[first-1].end)
                key = name if "{" in name else "{" + name + "}"
                args = ", ".join([name, *values, ".."])
                return f"{pattern.format(key)}({args})"
            return ", ".join(values) if grouped else " " + " ".join(values)

        src.replace(target.start if pattern else start, row[-1].end if pattern else stop, text)


@dataclass
class SharedHeader:
    """Insert captures and instance-specific inputs once, ahead of defaults."""
    source: Draft
    row: list[Token]
    first: int
    required: list[str]
    before: int | None
    sites: dict = field(default_factory=dict)
    arguments: dict = field(default_factory=dict)

    @property
    def name(self):
        return self.row[self.first-1].text

    def supply(self, inputs, actual):
        insert_inputs(self.source, self.row, self.first, inputs, False, self.before)
        names = [s.rsplit(" ", 1)[-1] for s in inputs]
        for site, arguments in self.arguments.items():
            arguments.extend(zip(names, actual(site)))


def _actuals(src, row):
    return {tuple(col for _, (col, _) in fields)
            for line, fields in src.trace("template_actuals") if row[0].line == line}


def _header(src, row):
    first, end = parameter_range(src, row)
    keys = {col: key for line, (key, col) in src.trace("template_formal") if line == row[0].line}
    fields = {keys[t.column]: t for t in row[first:end] if t.column in keys}
    default = next((t.column for t in row[first:end] if t.text == "="), None)
    required = sum(c < default for c in keys) - 1 if default else len(keys)
    return src, row[:end], first, fields, required


def before_defaults(src, head, sites):
    """Keep a grouped syntax operand after the required leading arguments."""
    _, _, _, fields, required = _header(src, src.rows[head[1]])
    if not required:
        return {}
    positions = {head: list(fields.values())[required].column}
    for site in sites:
        caller = src.files[site[0]]
        actuals = _actuals(caller, caller.rows[site[1]])
        if len(actuals) != 1:
            return {}
        cols, = actuals
        positions[site] = cols[required] if required < len(cols) else None
    return positions


def shared_expansions(fragments, rows, gaps, owner):
    targets = defaultdict(set)
    for head, fragment in fragments.items():
        if all(t.text != "fragment" for t in rows[head][1][:2]):
            continue
        for site in fragment.callers:
            targets[site].add(head)
    wrappers = {}
    selected = defaultdict(list)
    for head in sorted({h for heads in targets.values() if len(heads) > 1 for h in heads}):
        src, row, first, fields, required = _header(*rows[head])
        before = list(fields.values())[required].column if required < len(fields) else None
        renamed = src.renamed_formals.get(row[0].line, {})
        names = [renamed.get(k, k) for k in list(fields)[:required]]
        plan = SharedHeader(src, row, first, names, before)
        src.shared_templates[row[0].line] = plan
        for site in sorted(fragments[head].callers):
            caller, args = rows[site]
            line = args[0].line
            if line not in caller.shared_calls:
                gap, _ = gaps.get(site, (None, False))
                caller.shared_calls[line] = SharedExpansion(caller, args, gap, wrappers)
            call = caller.shared_calls[line]
            cols = next(cs for cs in _actuals(caller, args) if len(cs) == len(fields))
            enclosing = caller.renamed_formals.get(caller.template_lines.get(args[0].line), {})
            values = [enclosing.get(k, k) if c and c == call.gap else c for k, c in zip(fields, cols)]
            extra = plan.arguments[call.site] = []
            call.targets.append((plan, values, extra))
            if len(targets[site]) > 1:
                plan.sites[call.site] = call
                forwarded = {k for k in values if isinstance(k, str)}
                selected[site].append((fragments[head].inputs, forwarded))

    for site, choices in selected.items():
        # Different callbacks can use disjoint caller places. Pass a
        # spelling through each wrapper until the chosen fragment binds it.
        required = [slots | names for slots, names in choices]
        forwarded = set.union(*(names for _, names in choices))
        pending = [(site, set.union(*required) - set.intersection(*required))]
        while pending:
            call, names = pending.pop()
            if parent := owner.get(call):
                names = names & parent.inputs - parent.syntax - parent.written
                if names:
                    parent.syntax.update(names & forwarded)
                    for name in sorted(names - forwarded):
                        parent.member(name, name, {})
                    pending.extend((s, names) for s in parent.callers)
