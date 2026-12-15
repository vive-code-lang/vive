"""Supply the inputs of migrated template headers and their checked uses."""
from collections import defaultdict
from dataclasses import dataclass, field
from functools import cached_property
from pathlib import Path

from .draft import Draft, Token
from .templates import argument_start, move_defaults, parenthesized


def parameter_range(row):
    first = next(i for i, t in enumerate(row) if t.text in ("fragment", "family")) + 2
    end = next((i for i in range(first, len(row)) if row[i].text == "local"), len(row))
    return first, end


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
    """One authored call that selected several different fragment headers."""
    caller: Draft
    args: list[Token]
    before: int | None
    marker: bool
    targets: dict = field(default_factory=dict)
    moves: list = field(default_factory=list)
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
                template = src.files.get(Path(src.locate(owner or file)))
                if template and row in template.template_lines:
                    (path, pos), args = stack[i+1]
                    caller = (Path(src.locate(path)), pos), tuple(sorted(dict(args).items()))
                    selected[caller].add((template.path, template.template_lines[row]))
        return selected

    def supply(self, head, inputs, actual):
        (provider, header, first, before), direct = self.targets[head]
        insert_inputs(provider, header, first, inputs, False, before)
        for src, row, col in direct:
            insert_inputs(src, row, argument_start(row), actual((src.path, row[0].line)), False, col)
        if self.args[0].line not in self.caller.shared_markers:
            self.caller.shared_markers.add(self.args[0].line)
            for src, move in self.moves:
                src.replace(*move)
            if not self.marker:
                insert_inputs(self.caller, self.args, argument_start(self.args), [".."], False, self.before)


def _actuals(src, row):
    return {tuple(col for _, (col, _) in fields)
            for line, fields in src.trace("template_actuals") if row[0].line == line}


def _header(src, row):
    first, end = parameter_range(row)
    keys = {col: key for line, (key, col) in src.trace("template_formal") if line == row[0].line}
    fields = {keys[t.column]: t for t in row[first:end] if t.column in keys}
    default = next((t.column for t in row[first:end] if t.text == "="), None)
    required = sum(c < default for c in keys) - 1 if default else len(keys)
    return src, row[:end], first, fields, required


def before_defaults(src, head, sites, rows):
    """Keep a grouped syntax operand after the required leading arguments."""
    _, _, _, fields, required = _header(src, rows[head])
    if not required:
        return {}
    positions = {head: list(fields.values())[required].column}
    for site in sites:
        actuals = _actuals(src.files[site[0]], rows[site])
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
    for site, heads in targets.items():
        if len(heads) < 2:
            continue
        # Different callbacks can use disjoint caller places. Pass a
        # spelling through each wrapper until the chosen fragment binds it.
        required = [fragments[h].inputs for h in heads]
        pending = [(site, set.union(*required) - set.intersection(*required))]
        while pending:
            call, names = pending.pop()
            if parent := owner.get(call):
                names = names & parent.inputs - parent.syntax - parent.written
                if names:
                    for name in sorted(names):
                        parent.member(name, name, {})
                    pending.extend((s, names) for s in parent.callers)
        caller, args = rows[site]
        gap, _ = gaps.get(site, (None, False))
        actuals = _actuals(caller, args)
        if not actuals:
            continue
        # Insert one same-name range. At an existing marker, extend the
        # original range. Otherwise keep omitted defaults after the range.
        positions = sorted({c for cols in actuals for c in cols if c and (not gap or c < gap)})
        count = len(positions)
        headers = {h: _header(*rows[h]) for h in heads}
        slot = min(count, *(required for _, _, _, _, required in headers.values()))
        if gap and slot < count:
            continue
        shared = SharedExpansion(caller, args, positions[slot] if slot < count else None, bool(gap))
        for head, (src, row, first, fields, required) in headers.items():
            others = fragments[head].callers - {site}
            if any(len(targets[s]) > 1 or s in gaps for s in others):
                break
            direct = []
            for other in others:
                file, tokens = rows[other]
                cols, = _actuals(file, tokens)
                direct.append((file, tokens, cols[slot] if slot < len(cols) else None))
            names, at = list(fields), slot
            if slot < count < len(names):
                # The range must include the omitted defaults. Keep the
                # supplied overrides together after it.
                if not slot or slot != required or any(col for _, _, col in direct):
                    break
                move = move_defaults(row, first, fields, names[slot:], names[count:] + names[slot:count])
                if not move:
                    break
                shared.moves.append((src, move))
                at = count
            before = fields[names[at]].column if at < len(names) else None
            shared.targets[src.path, row[0].line] = (src, row, first, before), direct
        else:
            for path, line in shared.targets:
                caller.files[path].shared_templates[line] = shared
