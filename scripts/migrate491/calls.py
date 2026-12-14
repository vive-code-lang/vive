"""Preserve the draft reader's choice of calls, comparisons and tuple writes."""
from bisect import bisect_left
from itertools import pairwise
import re

from .assignments import local_sites
from .products import declarations
from .signatures import declaration_name
from .templates import NAME, expand_name


def _unexpanded_calls(src):
    """Locate literal call rows in skipped arms and unused templates."""
    if src.braced:
        return
    expanded = {line for file, rows in src.origins.items()
                for owner, line, *_ in rows if (owner or file) == str(src.path)}
    for _, _, body in declarations(src, {"proc", "fn", "fragment"}):
        for row in body:
            if row[0].line in expanded:
                continue
            if len(row) > 2 and row[1].text == ":":
                row = row[2:]
            if len(row) < 2 or not (NAME.match(row[1].text) or row[1].text in {".", "{"}):
                continue
            op = row[0].text
            if op in {"call", "tail", "fork", "parallel", "dispatch", "invoke"} or (
                    op == "match" and row[1].text == "call"):
                yield row


def _frame_operands(src):
    """Strip states from expanded storage groups and their literal counterparts in skipped calls."""
    marker = re.compile(rf"%\s*(?P<frame>{NAME.pattern})\s*(?P<suffix>\.\s*(?P<state>{NAME.pattern}))")
    ts = src.tokens
    sites = list(src.trace("frame_operands"))
    sites.extend((row[0].line, None) for row in _unexpanded_calls(src))
    for line, words in sites:
        start = bisect_left(ts, src.offset(line), key=lambda t: t.start)
        hits = []
        depth = 0
        last = line
        for i in range(start, len(ts)):
            t = ts[i]
            if t.line > last and not depth:
                break
            last = t.line
            depth += (t.text == "(") - (t.text == ")")
            if t.text == "%" and (match := marker.match(src.text, t.start)):
                if words is not None or not depth or ts[i - 1].text in {"(", ","}:
                    hits.append(match)

        def matches(bindings):
            def word(h):
                return f"%{expand_name(h['frame'], bindings)[1]}.{expand_name(h['state'], bindings)[1]}"
            return sorted(map(word, hits)) == sorted(words)

        if words is None or matches({}) or any(
            matches(args) for file, rows in src.origins.items()
            for owner, row, _, _, args in rows if (owner or file) == str(src.path) and row == line
        ):
            for h in hits:
                src.replace(*h.span("suffix"), "")
        else:
            src.review(src.offset(line), "omit states from the generated frame operands " + ", ".join(words))


def _empty_frames(src):
    events = src.trace("empty_frame")
    if not events:
        return
    frames = {p["name"]: [slot["name"] for slot in p["args"]] for p in src.procedures}
    cuts = {}
    for offset, (logical, defaults, caller, target, slots, expected) in events:
        site = re.match(r"[^()\n]*\(\s*\)", src.text[offset:])
        # The draft supplied a prefix of the caller's physical slots, even
        # when their names differed from the callee's declared places.
        fields = frames.get(target, expected)
        grouped = any(n.startswith("%") for n in fields)
        supplied = slots if grouped else frames.get(caller, slots)
        prefix = supplied[:len(fields)]
        if not site:
            src.review(offset, "supply the caller's leading frame places explicitly")
            continue
        if prefix == fields and not defaults:
            operands = ".."
        elif not grouped and len(prefix) == len(fields) and all(n.isidentifier() for n in prefix):
            operands = ", ".join(prefix)
        else:
            src.review(offset, "name the frame places supplied to " + target)
            continue
        cut = offset + site.end() - 1
        if cuts.setdefault(cut, operands) != operands:
            src.review(offset, "expanded calls select different frame places")
        if logical:
            src.replace(offset, offset, "invoke ")
    for cut, operands in cuts.items():
        src.replace(cut, cut, operands)


def _whole_names(src, tokens):
    """The draft concatenated neighboring words in types and bounds."""
    for a, b in pairwise(tokens):
        if not all(t.text[0].isalnum() or t.text[0] in "_`" for t in (a, b)):
            continue
        inputs = any((owner or file) == str(src.path) and row == a.line and
                     (a.text in bindings or b.text in bindings)
                     for file, rows in src.origins.items() for owner, row, _, _, bindings in rows)
        if inputs or src.text[a.end:b.start].strip():
            src.review(b.start, "spell the joined type name explicitly and preserve any template inputs")
        else:
            src.replace(a.end, b.start, "")
            for t in (a, b):
                if t.text.startswith("`"):
                    src.replace(t.start, t.end, t.text[1:-1])


def _type_reads(src):
    """Recover checked annotations and the heads of generic declarations."""
    names = {pos for pos, _ in src.trace("signatures")}
    ts = src.tokens
    for pos, (_, name) in src.trace("syntax_read"):
        if "<" in name:
            names.add(pos)
        i = bisect_left(ts, pos, key=lambda t: t.start)
        if i == len(ts) or ts[i].start != pos:
            continue
        j = i
        while name and j < len(ts) and name.startswith(word := ts[j].text.strip("`")):
            name = name[len(word):]
            j += 1
        if not name and j > i + 1:
            _whole_names(src, ts[i:j])
    return {t.start + len(declaration_name(ts, i)) for i, t in enumerate(ts) if t.start in names}


def _applications(src):
    """An indexed place could turn balanced angles into two comparisons."""
    decisions = {}
    for pos, call in src.trace("applications"):
        if decisions.setdefault(pos, call) != call:
            src.review(pos, "one expansion uses < for type arguments and another for comparison")
    heads = _type_reads(src)
    if not heads and not decisions:
        return
    ts = src.tokens
    for i, (left, right) in enumerate(pairwise(ts), 1):
        pos = right.start
        if right.text != "<":
            continue
        if decisions.get(pos, left.end in heads):
            _whole_names(src, ts[i:after_type_args(ts, i)])
        if pos not in decisions:
            continue
        if decisions[pos] and left.end < pos:
            if src.text[left.end:pos].strip():
                src.review(pos, "move the type arguments next to the callee")
            else:
                src.replace(left.end, pos, "")
        elif not decisions[pos] and left.end == pos:
            src.replace(pos, right.end, " <" if src.text[right.end:right.end+1].isspace() else " < ")


def after_type_args(tokens, i):
    if i < len(tokens) and tokens[i].text == "<":
        depth = 0
        while i < len(tokens):
            depth += tokens[i].text.count("<") - tokens[i].text.count(">")
            i += 1
            if depth == 0:
                break
    return i


def _tuple_inputs(src, offset):
    # Only a final bare range can bind the draft's named tuple. A spaced
    # statement needs parentheses when it becomes the RHS of an assignment.
    ts = src.tokens
    i = bisect_left(ts, offset, key=lambda t: t.start) + 1
    depth = 0
    while i < len(ts):
        word = ts[i].text
        if depth or word == "[":
            depth += (word == "[") - (word == "]")
            i += 1
        elif word == ".":
            i += 2
        else:
            break
    i = after_type_args(ts, i)
    if i >= len(ts) or ts[i].text == "(":
        return
    for j in range(i, len(ts) - 1):
        if ts[j].line != ts[i].line or ts[j].text == ";":
            break
        if ts[j].text == ".." and ts[j+1].text == "?":
            src.replace(ts[i-1].end, ts[i].start, "(")
            src.replace(ts[j].end, ts[j+1].start, ")")
            return


def rewrite(src):
    workers = {(pos, name) for pos, _, name, _ in src.value_calls}
    for offset, (name, spelling) in src.trace("instruction_calls"):
        # Worker selection already supplies the qualified or quoted target.
        if spelling == f"`{name}`" and (offset, name) in workers:
            continue
        if src.text.startswith(name, offset):
            src.replace(offset, offset + len(name), spelling)
        else:
            src.review(offset, f"spell the generated target as {spelling} to retain the draft operation")
    _applications(src)
    _frame_operands(src)
    _empty_frames(src)
    actions = {}
    shared = {(line, name) for line, _, name in local_sites(src, "shared")}
    src.tuple_vacancies = set()
    for offset, binding in src.trace("calls"):
        if binding == "receiver":
            # Method selection supplies the procedure and its first argument.
            continue
        if isinstance(binding, str) and binding.startswith("call"):
            end = offset + len(binding)
            if src.text[offset:end] != binding or not src.text[end:end + 1].isspace():
                src.review(offset, "write the physical call as invoke followed by the target")
                continue
            policy = "" if binding == "call" else binding.removeprefix("call.") + " "
            src.replace(offset, end, policy + "invoke")
            continue
        if binding == "invoke":
            prefix = "invoke "
        else:
            names, known = zip(*binding)
            line = src.position(offset)[0]
            updating = src.braced or any(known) or any((line, n) in shared for n in names)
            if updating:
                # An update needs all places allocated. The assignment events
                # provide the draft type and scope of each fresh result.
                src.tuple_vacancies.update((line, n) for n, existing in binding if not existing)
            _tuple_inputs(src, offset)
            prefix = ", ".join(names) + (" = " if updating else " := ")
        if actions.setdefault(offset, prefix) != prefix:
            src.review(offset, "expanded calls bind different result places")
    for offset, prefix in actions.items():
        src.replace(offset, offset, prefix)
