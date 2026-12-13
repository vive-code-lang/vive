"""Retain draft arithmetic widths with explicit conversions at the original use."""
from collections import defaultdict
from dataclasses import dataclass
from itertools import groupby
from pathlib import Path
import re

from .captures import insert_inputs

_WORD_FIELDS = {"bits", "bit_width", "bit_mask", "msb_mask", "is_signed",
                "fraction_bits", "exponent_bits", "exponent_bias"}
_SLOTS = {"masked", "maskedShift", "predicate", "storedBits"}
_ADVISORY = _SLOTS | {"arm", "armMagnitude", "receiver"}


def _shared_results(src):
    # Preserve an update on refusal by binding the producer directly.
    bindings = {}
    for start, (direct, (file, points)) in src.trace("word_call"):
        spans = bindings.setdefault(start, set())
        if not direct:
            spans.add(None)
            continue
        source = src.files.get(Path(file), src)
        coords = [source.authored(file, *point) for point in points or []]
        if not coords or any(path != src.path for path, _, _ in coords):
            src.review(start, "bind the inner call to preserve its result on refusal")
            continue
        a, b, end = (src.offset(line, col) for _, line, col in coords)
        if not start < a < b < end:
            src.review(start, "locate the inner call before expansion")
            continue
        spans.add((a, b, end))
    for start, spans in bindings.items():
        if len(spans) > 1:
            src.review(start, "expansions differ in the result they publish on refusal")
        elif spans and None not in spans:
            a, b, end = spans.pop()
            src.replace(start, end, lambda render, a=a, b=b: render(a, b))


def _word_literals(src):
    """Locate word properties and the static aliases that the draft folded to literals."""
    ends = {}
    scope = []
    windows = []
    for _, cells in groupby(src.tokens, key=lambda t: t.line):
        row = list(cells)
        indent = row[0].column
        while scope and scope[-1][0] > indent:
            scope.pop()
        names = {name: raw for _, name, raw in scope}
        for i, t in enumerate(row):
            if t.text == "[":
                windows.append(i and row[i-1].end in ends)
            elif t.text == "]" and windows and windows.pop():
                ends[t.end] = None
            elif i and t.text in _WORD_FIELDS and row[i-1].text == ".":
                ends[t.end] = None
            elif names.get(t.text):
                ends[t.end] = names[t.text]
            elif i and t.text in (")", "}") and row[i-1].end in ends:
                ends[t.end] = ends[row[i-1].end]
        if row[0].text == "static" and len(row) >= 4:
            k = 2 if row[1].text == "let" else 1
            braced = row[k].text == "{"
            marker = k + (3 if braced else 1)
            if marker < len(row) and row[marker].text in ("=", ":="):
                body = row[marker+1:]
                raw = src.text[body[0].start:body[-1].end] if any(t.end in ends for t in body) else None
                scope.append((indent, row[k+1 if braced else k].text, raw))
    return ends


def _cast(ty, value, negative):
    if negative:
        value = f"i64.from_bits({value})"
        if ty == "i64":
            return value
    return f"{ty}({value})"


def _fixed_encoding(expr, caller):
    # A family can construct different endpoints at the same source location.
    body = re.sub(r"word\s*\(|[()\s]", "", expr).removeprefix("-")
    width = r"(?:0[xX][\da-fA-F_]+|\d[\d_]*)" if caller else r"\{?\w+\}?"
    body = re.sub(rf"\[\.\.{width}\]", "", body)
    value = re.sub(r"(?:\.bits)+$", "", body)
    if value != body and re.fullmatch(r"true|false|0[xX][\da-fA-F_]+|\d[\d_]*", value):
        return True
    root, _, prop = value.rpartition(".")
    if prop not in _WORD_FIELDS and prop not in ("min", "max", "inf", "nan"):
        return False
    carrier = r"(?:[iu](?:8|16|32|64)|f(?:16|32|64)|bf16|word)" if caller else r"\w+(?:\.\w+)*"
    return root not in caller and re.fullmatch(carrier, root)


@dataclass(frozen=True)
class _Encoding:
    actual: str
    selector: str

    def argument(self, src, row, first):
        # Copy the migrated expression, including any new Boolean condition.
        tokens = row[first:]
        stops = {t.end for t in tokens}
        pattern = re.compile(r"\s+".join(map(re.escape, self.actual.split())))
        spans = [m.span() for t in tokens if (m := pattern.match(src.text, t.start)) and m.end() in stops]
        if len(spans) != 1:
            src.review(row[0].start, "pass the encoded value as a separate template input")
            return self.actual
        span, = spans
        if self.selector:
            return lambda: f"(({src.apply(span)}){self.selector})"
        return lambda: f"word({src.apply(span)})"


def _encoding(expr, caller, predicate):
    # An immediate outside the refinement needs a digit. An instance that
    # computed the same operand must pass its word expression instead.
    source = re.sub(r"[()\s]", "", expr)
    match = re.fullmatch(r"(\w+)(\.bits(?:\[\.\.\{?\w+\}?\])?)", source)
    if not match or match[1] not in caller:
        return None
    selector = re.sub(r"\{(\w+)\}", lambda m: caller.get(m[1], m[0]), match[2])
    return _Encoding(caller[match[1]], "" if predicate else selector)


def instance_key(file, bindings, line=None):
    # Identical written operands can denote different types in different callers.
    return str(file), line, tuple(sorted(bindings.items()))


def instance_arguments(src, requests):
    """Share a formal among operands needing the same value at every family use."""
    if not requests:
        return {}
    rows, calls = {}, defaultdict(list)
    for file in src.files.values():
        for line, tokens in groupby(file.tokens, key=lambda t: t.line):
            rows[file.path, line] = list(tokens)
        for call, (owner, (header, bindings)) in file.trace("family_use"):
            if Path(file.locate(owner)) == src.path:
                calls[header].append(((file.path, call), instance_key(file.path, dict(bindings))))
    used = {t.text for t in src.tokens}
    parameters, result = {}, {}
    for role, (pos, base, instances) in requests.items():
        common = set.intersection(*({key + suffix for key, arg in binding for suffix in ("", ".from_bits")
                                     if values == {arg + suffix}}
                                    for (_, _, binding), values in instances.items()))
        if len(common) == 1:
            result[role], = common
            continue
        head = src.template_lines.get(src.position(pos)[0])
        inputs = defaultdict(set)
        for site, key in calls[head]:
            exact = key[0], site[1], key[2]
            inputs[site].update(instances.get(exact, instances.get(key, {None})))
        if not inputs or any(len(ts) != 1 or None in ts for ts in inputs.values()):
            src.review(pos, f"pass a separate {base.replace('_', ' ')} to each template instance")
            continue
        actual = tuple(sorted((site, next(iter(ts))) for site, ts in inputs.items()))
        if (head, actual) not in parameters:
            name, index = base, 1
            while name in used:
                name, index = f"{base}{index}", index + 1
            used.add(name)
            parameters[head, actual] = name
            row = rows[src.path, head]
            first = next(i for i, token in enumerate(row) if token.text == "family") + 2
            front = any(t.text == "=" for t in row[first:])
            insert_inputs(src, row, first, [name], front)
            for site, value in actual:
                args = rows[site]
                first = {"instantiate": 2, "defaults": 3}.get(args[0].text, 1)
                file = src.files[site[0]]
                if isinstance(value, _Encoding):
                    value = value.argument(file, args, first)
                insert_inputs(file, args, first, [value], front)
        result[role] = parameters[head, actual]
    return result


def rewrite(src):
    _shared_results(src)
    for pos, name in sorted(set(src.trace("word_constructor"))):
        # An imported template can spell a built-in literally or receive
        # it as syntax. Only the latter sees the caller's constructor.
        line = src.position(pos)[0]
        if name in src.bindings["used"] or any(
                owner == str(src.path) and row == line and name in bindings.values()
                for rows in src.origins.values() for owner, row, _, _, bindings in rows):
            src.review(pos, f"The draft used the built-in {name}. Rename the type or its import to keep that operation.")
    casts = {}
    offsets, amounts = set(), {}
    events = src.trace("numbers")
    raw = _word_literals(src) if events else {}
    needed = {start for start, (_, (reason, _)) in events if reason == "value"}
    slots = {start for start, (_, (reason, _)) in events if reason in _SLOTS}
    widths, overrides = {}, defaultdict(dict)
    predicates, receivers = set(), {}
    negative = set()
    arms, magnitudes = {}, defaultdict(set)
    for start, (ty, (reason, last)) in events:
        # A signed peer matters only if another instance needs a conversion.
        if reason == "peer" and start not in needed:
            continue
        if reason == "choice":
            # Draft layout turned inline choices into two separate assignments.
            before = src.text[src.text.rfind("\n", 0, start) + 1:start]
            if not re.search(r"=>?\s*if\b.*\b(?:then|else)\s*$", before):
                continue
        folded = reason in ("literal", "negated", "offset", "amount")
        if last is None:
            if not folded and reason not in _ADVISORY:
                src.review(start, f"insert an explicit {ty} conversion in the generated expression")
            continue
        filename, (line, col) = last
        source = src.files.get(Path(filename), src)
        origins = source.origins.get(source.locate(filename))
        caller = origins[line - 1][4] if origins else {}
        file, line, col = source.authored(filename, line, col)
        if folded and (file != src.path or src.offset(line, col) not in raw):
            continue
        if file != src.path or src.offset(line, col) <= start:
            # Both ends of an operand inside substituted syntax can map
            # to the same formal. Its type alone requests no conversion.
            if reason not in _ADVISORY:
                src.review(start, f"locate the operand that needs conversion to {ty} before expansion")
            continue
        span = start, src.offset(line, col)
        key = instance_key(source.locate(filename), caller)
        if reason in ("bitInput", "receiver"):
            receivers.setdefault(span, {}).setdefault(key, set()).add(ty)
            if reason == "bitInput":
                predicates.add(span)
            continue
        if reason in _SLOTS:
            role = span, reason == "maskedShift"
            widths.setdefault(role, {}).setdefault(key, set()).add("word")
            if reason == "maskedShift":
                continue
            if reason in ("predicate", "storedBits"):
                ty = _encoding(src.text[start:span[1]], caller, reason == "predicate")
                if ty is None:
                    continue
            reason = "amount"
        if reason in ("arm", "offset", "amount"):
            observations = arms if reason == "arm" else amounts
            observations.setdefault(span, {}).setdefault(key, set()).add(ty)
            if reason == "offset":
                offsets.add(span)
            continue
        if reason == "armMagnitude":
            expr = raw.get(span[1]) or src.text[start:span[1]]
            magnitudes[span].add(ty if _fixed_encoding(expr, caller) else None)
            continue
        if reason == "digit":
            text = src.text[start:span[1]].strip("() \t\r\n")
            spelling = "true" if ty == "1" else "false"
            if text.removeprefix("-").strip("() \t\r\n") == spelling:
                # Unary minus checked the subtraction in the receiving type.
                src.replace(*span, f"(0 - {ty})" if text.startswith("-") else ty)
            else:
                src.review(start, f"write the numeric operand {ty} before expansion")
            continue
        if reason == "negated":
            negative.add(span)
        suffix = ".from_bits" if reason == "representation" else ""
        if start in slots and reason in ("value", "shift", "representation"):
            overrides[span, reason == "shift"].setdefault(key, set()).add(ty + suffix)
        aliases = {key + suffix for key, value in caller.items() if value == ty}
        if reason == "literal":
            # A conversion may itself have supplied the observed slot.
            prefix = src.text[src.text.rfind("\n", 0, start) + 1:start]
            ctor = re.search(r"([\w.]+)\s*\(\s*$", prefix)
            if ctor and ctor[1] in aliases | {ty} and src.text[span[1]:].lstrip().startswith(")"):
                continue
        types, common = casts.setdefault((span, reason == "shift"), (set(), aliases))
        types.add(ty + suffix)
        common.intersection_update(aliases)

    requests = {}
    for span in sorted(predicates):
        if not any(a <= span[0] < span[1] <= b for a, b in offsets):
            casts[span, False] = {"word"}, set()
            widths[span, False] = receivers[span]
    for span in sorted(offsets):
        casts.pop((span, False), None)
        expr = raw[span[1]] or src.text[span[0]:span[1]]
        instances = amounts[span]
        values = set().union(*instances.values())
        if len(values) == 1 and all(_fixed_encoding(expr, dict(key)) for _, _, key in instances):
            src.replace(*span, values.pop())
        else:
            requests[span, False] = span[0], "integer_offset", instances
    for role, instances in widths.items():
        instances = instances | overrides[role]
        if role in casts and len(set().union(*instances.values())) > 1:
            requests[role] = role[0][0], "operand_type", instances
    for span, instances in arms.items():
        types = set().union(*instances.values())
        if (span, False) in casts and "word" in types and len(types) > 1:
            requests[span, False] = span[0], "choice_type", instances
    selected = instance_arguments(src, requests)
    for span in offsets:
        if (span, False) in selected:
            src.replace(*span, selected[span, False])
    for (span, shift), (types, aliases) in casts.items():
        start, end = span
        # A bare shift with a word count needs no draft cast. Its narrower
        # instances must use the template parameter even if all report u32.
        if (span, shift) in selected:
            ty = selected[span, shift]
            if span in negative:
                # The word instance checked or wrapped the subtraction from zero.
                values = magnitudes[span]
                if len(values) == 1 and None not in values:
                    src.replace(start, end, f"{ty}(-{values.pop()})")
                else:
                    src.review(start, "pass the negative literal for each selected type")
                continue
        elif len(aliases) == 1 and types != {"word"}:
            ty, = aliases
        elif len(types) == 1:
            ty, = types
        else:
            src.review(start, "use a type parameter for " + ", ".join(sorted(types)))
            continue
        negated = (start, end) in negative
        if negated:
            # The positive magnitude of a signed minimum does not fit its type.
            minus = re.match(r"[\s(]*-", src.text[start:end])
            if not minus:
                src.review(start, "spell the negation of this raw encoding before expansion")
                continue
            pos = start + minus.end() - 1
            src.replace(pos, pos + 1, "0 -% ")
        # A surrounding conversion consumes the shift at its original width.
        src.replace(start, end, lambda render, a=start, b=end, t=ty, neg=negated: _cast(t, render(a, b), neg),
                    order=-1 if span in predicates else int(shift))
