"""Preserve the draft reader's choice of calls, comparisons and tuple writes."""
from bisect import bisect_left
from itertools import pairwise
import re

from .assignments import local_sites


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


def _applications(src):
    """An indexed place could turn balanced angles into two comparisons."""
    decisions = {}
    for pos, call in src.trace("applications"):
        if decisions.setdefault(pos, call) != call:
            src.review(pos, "one expansion uses < for type arguments and another for comparison")
    if not decisions:
        return
    for left, right in pairwise(src.tokens):
        pos = right.start
        if right.text != "<" or pos not in decisions:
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
    for offset, (name, spelling) in src.trace("instruction_calls"):
        if src.text.startswith(name, offset):
            src.replace(offset, offset + len(name), spelling)
        else:
            src.review(offset, f"spell the generated target as {spelling} to retain the draft operation")
    for offset, name in sorted(set(src.trace("case_calls"))):
        src.review(offset, f"{name} now constructs a variant case here. "
                           "Invoke the procedure explicitly or bind its result in a fresh inferred local first")
    _applications(src)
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
