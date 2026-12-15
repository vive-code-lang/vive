"""Preserve the receiver declarations selected by the draft compiler."""
from bisect import bisect_left
from collections import defaultdict

from .calls import after_type_args
from .names import fresh_alias


def receiver_call(ts, i, method):
    """Locate the receiver, selected member and argument list in written source."""
    if i and ts[i - 1].text == ".":
        # Indexed calls carry the member's site. Walk back through fields
        # and balanced subscripts, including nested calls in an index.
        member = i
        while i and ts[i - 1].text == ".":
            i -= 2
            while i >= 0 and ts[i].text == "]":
                depth = 1
                i -= 1
                while i >= 0 and depth:
                    depth += (ts[i].text == "]") - (ts[i].text == "[")
                    i -= 1
    else:
        # A simple path carries the site of its first name.
        member = i
        while member + 2 < len(ts) and ts[member + 1].text == ".":
            member += 2
    if i < 0 or i == member:
        return None
    spelling = "{" + method + "}" if ts[member].text == "{" and "{" not in method else method
    stop = bisect_left(ts, ts[member].start + len(spelling), member, key=lambda t: t.start)
    if "".join(t.text for t in ts[member:stop]) != spelling:
        return None
    return i, member, after_type_args(ts, stop)


def select_receiver(src, span, roles, emit):
    """Keep differing operands in the caller's lexical scope."""
    # Number choices in row order so correlated operands share one selector.
    choices = list(dict.fromkeys(value for _, _, value in roles))
    if len(choices) == 1:
        src.replace(*span, lambda render: emit(render, choices[0]))
        return
    indices = {value: str(i) for i, value in enumerate(choices)}
    uses = [(src, site, rows, indices[value]) for site, rows, value in roles]
    src.bound_names[span] = [("receiver_mode", uses)]
    src.frame_variants[span] = src.position(span[0])[0]
    src.receiver_variants[span] = lambda render, n: emit(render, choices[n])


def _direct(src, i, method, target, mode, physical):
    """Move a selected place to the first input, retaining nested edits."""
    ts = src.tokens
    site = receiver_call(ts, i, method)
    if not site:
        src.review(ts[i].start, f"write an explicit call to {target}")
        return
    offset = ts[i].start
    i, member, args = site
    grouped = args < len(ts) and ts[args].text == "("
    prefix = "invoke " if physical else ""
    comma = ", " if grouped and ts[args + 1].text != ")" else ""
    begin, end = ts[i].start, ts[args if grouped else args - 1].end

    fields = src.receiver_copies.get(offset, {})

    def call(render, access):
        mode, copies = access

        def operand(index, a, b):
            value = render(a, b)
            return f"{src.receiver_value}({value})?" if index in copies else value

        marker = "edit " if mode == "edit" else mode
        place = operand(0, begin, ts[member - 1].start)
        if method == target:
            callee = render(ts[member].start, end)
        else:
            last = member + 2 if ts[member].text == "{" else member
            callee = target + render(ts[last].end, end)
        gap = "" if grouped else " "
        text = f"{prefix}{callee}{gap}{marker}{place}{comma}"
        cursor = end
        for j, (a, b) in sorted(fields.items()):
            text += render(cursor, a) + operand(j, a, b)
            cursor = b
        return text

    span = begin, max((b for _, b in fields.values()), default=end)
    if mode is None:
        select_receiver(src, span, src.direct_receivers[offset], call)
    else:
        src.replace(*span, lambda render: call(render, (mode, ())))


def _namespace(src):
    for row in src.rows.values():
        if row[0].text == "namespace" and len(row) >= 4 and row[-2].text == "for":
            src.replace(row[-3].end, row[-1].end, "")


def rewrite(src):
    if src.receiver_copies or src.separate_windows:
        # Read the value at the operand, including inside a conditional expression.
        src.receiver_value = fresh_alias(src, "receiver_value")
        src.replace(len(src.text), len(src.text), f"\nfn {src.receiver_value}<T>(val x:T):T => x\n")
    _namespace(src)
    if not src.trace("methods") and not src.selected_methods:
        return
    # A positional result also needs positional inputs in the complete frame.
    for at, (end, roles) in src.receiver_prefixes.items():
        if at != end or any(text for _, _, text in roles):
            def prefix(render, text, span=(at, end)):
                # Consume any substitutions in the label the binder removed.
                render(*span)
                return text
            select_receiver(src, (at, end), roles, prefix)

    physical = src.physical_receivers
    bound = set(src.trace("bound_methods"))
    explicit = src.direct_receivers
    exports = dict(src.bindings["exports"])
    by_name = defaultdict(set)
    direct = defaultdict(set)
    for offset, (method, target, origin, mode, receiver, protocol) in src.trace("methods"):
        if name := src.supplied_methods.get(offset):
            if offset in physical or offset in explicit:
                # A complete frame takes each place in the selected worker's mode.
                direct[offset].add((name, name, None if offset in explicit else ""))
            continue
        if offset in explicit and not protocol:
            direct[offset].add((method, target, None))
            continue
        automatic = (offset, target) in bound
        method, target, receiver = (s.partition("<")[0] for s in (method, target, receiver))
        if name := src.worker_inputs.get(offset):
            if method != target or protocol:
                src.review(offset, "Pass the selected method as a family input and call it directly")
            direct[offset].add((name, name, mode))
            continue
        if protocol:
            owner = src.protocol_aliases.get(offset, target.removesuffix("_" + method))
            target = f"{owner}.{method}"
        else:
            owner = target
            automatic = target == f"{receiver}_{method}" and receiver in exports.get(origin, ())
        if offset in physical or not automatic:
            src.bindings["used"].append(owner)
            src.bindings["origins"].append([owner, origin])
        if offset in physical or offset in explicit:
            direct[offset].add((method, target, None if offset in explicit else mode))
        else:
            by_name[method].add((offset, target, mode, automatic))

    selected = []
    for method, calls in sorted(by_name.items()):
        if all(auto for _, _, _, auto in calls):
            continue
        targets = {target for _, target, _, _ in calls}
        if len(targets) == 1:
            target = targets.pop()
            selected.append(target if target.rsplit(".", 1)[-1] == method else f"{target} as {method}")
        else:
            # One selector would redirect a caller of the other declaration.
            for offset, target, mode, auto in calls:
                if not auto:
                    direct[offset].add((method, target, mode))

    for offset, choices in direct.items():
        if len(choices) != 1 or offset not in src.token_index:
            src.review(offset, "write explicit calls for the expanded receiver")
        else:
            _direct(src, src.token_index[offset], *choices.pop(), offset in physical)
    selected.extend(sorted(src.selected_methods.difference(selected)))
    if selected:
        line = "methods " + ", ".join(selected) + "\n"
        if src.braced:
            src.replace(len(src.text), len(src.text), "\n" + line)
        else:
            imports = {item["line"] for item in src.imports}
            first = next(t.start for t in src.tokens if t.line not in imports)
            src.replace(first, first, line, order=-1)
