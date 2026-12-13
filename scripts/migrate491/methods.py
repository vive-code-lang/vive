"""Preserve the receiver declarations selected by the draft compiler."""
from collections import defaultdict
from itertools import groupby


def _direct(src, i, method, target, mode, physical):
    """Move a selected place to the first input, retaining nested edits."""
    ts = src.tokens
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
    if i < 0 or i == member or ts[member].text != method:
        src.review(ts[member].start, f"write an explicit call to {target}")
        return
    args = member + 1
    if args < len(ts) and ts[args].text == "<":
        depth = 0
        while args < len(ts):
            depth += ts[args].text.count("<") - ts[args].text.count(">")
            args += 1
            if depth == 0:
                break
    if args + 1 >= len(ts) or ts[args].text != "(":
        src.review(ts[member].start, f"write an explicit argument list for {target}")
        return
    prefix = "invoke " if physical else ""
    marker = "edit " if mode == "edit" else mode
    comma = ", " if ts[args + 1].text != ")" else ""
    begin, end = ts[i].start, ts[args].end

    def call(render):
        place = render(begin, ts[member - 1].start)
        applied = render(ts[member].end, end)
        return f"{prefix}{target}{applied}{marker}{place}{comma}"

    src.replace(begin, end, call)


def _namespace(src):
    for _, tokens in groupby(src.tokens, key=lambda t: t.line):
        row = list(tokens)
        if row[0].text == "namespace" and len(row) >= 4 and row[-2].text == "for":
            src.replace(row[-3].end, row[-1].end, "")


def _template_rows(src):
    """Receiver selections in this file do not bind an importing caller."""
    starts = set(src.trace("template_headers"))
    if starts:
        exported = False
        for line, tokens in groupby(src.tokens, key=lambda t: t.line):
            if next(tokens).column == 1:
                exported = line in starts
            if exported:
                yield line


def rewrite(src):
    _namespace(src)
    if not src.trace("methods"):
        return
    for offset, values in src.trace("receiver_defaults"):
        if values:
            src.replace(offset, offset, ", ".join(map(str, values)) + ", ")

    physical = {i for i, kind in src.trace("calls") if kind == "receiver"}
    templates = set(_template_rows(src))
    bound = set(src.trace("bound_methods"))
    exports = dict(src.bindings["exports"])
    by_name = defaultdict(set)
    direct = defaultdict(set)
    for offset, (method, target, origin, mode, receiver, protocol) in src.trace("methods"):
        automatic = (offset, target) in bound
        method, target, receiver = (s.partition("<")[0] for s in (method, target, receiver))
        if protocol:
            owner = target.removesuffix("_" + method)
            target = f"{owner}.{method}"
        else:
            owner = target
            automatic = target == f"{receiver}_{method}" and receiver in exports.get(origin, ())
        if offset in physical or not automatic:
            src.bindings["used"].append(owner)
            src.bindings["origins"].append([owner, origin])
        if offset in physical or (not automatic and src.position(offset)[0] in templates):
            direct[offset].add((method, target, mode))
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

    indices = {t.start: i for i, t in enumerate(src.tokens)} if direct else {}
    for offset, choices in direct.items():
        if len(choices) != 1 or offset not in indices:
            src.review(offset, "write explicit calls for the expanded receiver")
        else:
            _direct(src, indices[offset], *choices.pop(), offset in physical)
    if selected:
        line = "methods " + ", ".join(selected) + "\n"
        if src.braced:
            src.replace(len(src.text), len(src.text), "\n" + line)
        else:
            imports = {item["line"] for item in src.imports}
            first = next(t.start for t in src.tokens if t.line not in imports)
            src.replace(first, first, line, order=-1)
