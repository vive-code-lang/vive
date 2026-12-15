"""Preserve draft late reads and locally handled selection failures."""
from dataclasses import dataclass
import re

from .edits import indent, source_lines, split_tokens
from .names import type_names
from .methods import receiver_call, select_receiver
from .values import fresh


def _arguments(tokens, separators):
    opening = next((i for i, t in enumerate(tokens) if t.text in ("[", "(")), None)
    if opening is None:
        raise ValueError("locate the draft call and its argument list")
    if tokens[opening].text == "(":
        depth = 1
        for i in range(opening + 1, len(tokens)):
            depth += (tokens[i].text == "(") - (tokens[i].text == ")")
            if not depth:
                return [ts for ts, _ in split_tokens(tokens[opening + 1:i], {","}, separators)], tokens[i + 1:]
    # A whitespace call can forward other places on either side of a cut.
    args, depth = [], 0
    for i, t in enumerate(tokens):
        if not depth and t.text in ("else", "->", "either", "?"):
            return args, tokens[i:]
        if not args or (not depth and t.start != tokens[i - 1].end):
            args.append([])
        args[-1].append(t)
        depth += (t.text == "[") - (t.text == "]")
    return args, []


def _expanded(args, forwards):
    """Pair each draft input with its written override or the field range supplying it."""
    pending = iter(args)
    written = []
    for arg in pending:
        roles = forwards.get(arg[0].start) if arg and arg[0].text == ".." else None
        if roles is None:
            written.append((arg, None))
            continue
        root = "".join(t.text for t in arg[1:] if t.text != "..")
        for name, value in roles:
            if value == "":
                written.append((next(pending), None))
            else:
                expression = value or f"{root}.{name}"
                written.append((arg, (arg[0].start, name, expression)))
    return written


@dataclass
class _TestFrame:
    calls: list
    copy_order: dict | None = None

    def label(self, src, offset, name, names):
        if not any(rows for _, rows, _ in self.calls):
            return name
        # A static loop emits each copy in the same procedure's label scope.
        from .numbers import instance_arguments, observed_instance
        ids, ordinal = {}, 0
        for site, rows, _ in self.calls:
            _, use = observed_instance(src, *site, rows=rows)
            if use in ids:
                continue
            while (label := f"{name}_{ordinal}") in names:
                ordinal += 1
            names.add(label)
            ids[use] = {str(ordinal)}
        request = {offset: (offset, "selected_operand", ids)}
        index = instance_arguments(src, request, unused="_").get(offset)
        return f"{name}_{{{index}}}" if index else name


def _test_frames(src, events):
    """Keep repeated selection failures and receiver reads in their own rows."""
    tests = {i: [] for i, rule, order in events if rule is _residents or order["tested"]}
    if not tests:
        return {}
    for at, (site, (rows, _, _, order)) in src.trace("worker_access"):
        if at in tests:
            tests[at].append((site, rows, order))
    frames = {i: _TestFrame(calls) for i, calls in tests.items() if len(calls) > 1}
    for at, frame in frames.items():
        if at not in src.physical_receivers:
            continue
        orders = [order for _, _, order in frame.calls]
        if not all(e and e["tested"] for e in orders):
            continue
        kinds = {e["inputs"][0][0]: e for e in orders}
        if "place" in kinds and kinds.keys() <= {"place", "field", "snapshot"}:
            copy = kinds.get("snapshot", kinds.get("field"))
            if copy and all(e["late"] == copy["late"] and e["inputs"][1:] == copy["inputs"][1:] for e in orders):
                frame.copy_order = copy
    return frames


def _unlabel(src, tokens):
    if len(tokens) > 1 and tokens[1].text == ":":
        return tokens[2:]
    if tokens and (prefix := src.receiver_prefixes.get(tokens[0].start)):
        return [t for t in tokens if t.start >= prefix[0]]
    return tokens


def _rewrite(src, offset, event, args, suffix, names, receiver, frame):
    fields = event["inputs"]
    last_copy = max((i + 1 for i, (kind, _) in enumerate(fields) if kind == "snapshot"), default=0)
    computed = event["late"] or last_copy > 0 or any(kind in ("value", "selected") for kind, _ in fields)
    computed |= any(t.text == "(" for arg, _ in args for t in arg)
    # A receiver at position zero is independent of any later defaults or forwarding.
    only_receiver = receiver and last_copy == 1 and not (event["late"] or event["tested"])
    if computed and not only_receiver and len(args) != len(fields):
        raise ValueError("bind the computed arguments of this expanded call explicitly")
    if last_copy and not (event["late"] or event["tested"]):
        # Later expressions can run at the call after the required field reads.
        args, fields = args[:last_copy], fields[:last_copy]
    steps, checks, moves = [], [], []
    bounds = {}

    def fresh():
        i = len(steps)
        while (name := f"_arg{i}") in names:
            i += 1
        names.add(name)
        return name

    def hold(ts, ty="word", required=False):
        a, b = ts[0].start, ts[-1].end
        plain = ts[0].text if not required and len(ts) == 1 else None
        if plain and (plain.isdigit() or not computed):
            return plain
        # Adjacent windows must share a cut for the disjointness proof.
        if plain in bounds:
            moves.append((a, b, bounds[plain]))
            return bounds[plain]
        src.bindings["used"].extend(type_names(ty))
        name = fresh()
        if plain:
            bounds[plain] = name
        else:
            bounds.clear()
        label = f"{name}:{ty}" if ty else name
        steps.append((f"{label} := ", a, b))
        moves.append((a, b, name))
        return name

    minimum = {}
    units = [ty for kind, ty in fields if kind == "window"]
    windows = 0
    for i, (arg, forwarded) in enumerate(args):
        kind, ty = fields[i] if computed else ("place", "")
        arg = _unlabel(src, arg)
        if kind == "selected":
            raise ValueError("preserve the selected place while staging this call")
        if forwarded and kind in ("snapshot", "field", "value"):
            site, role, expression = forwarded
            name = src.saved_fields[site, role] = fresh()
            steps.append((f"{name} := {expression}", 0, 0))
            continue
        if kind in ("snapshot", "field"):
            if arg[0].text == "..":
                src.replace(arg[0].start, arg[-1].end, ty)
            hold(arg, "", required=True)
            continue
        if kind == "value":
            hold(arg, "" if receiver and i == 0 else ty, required=True)
            continue
        if not arg or arg[-1].text != "]":
            continue
        windows += 1
        left = next(j for j, t in enumerate(arg) if t.text == "[")
        path = arg[:left]
        if path and path[0].text == "edit":
            path = path[1:]
        parts = list(split_tokens(arg[left + 1:-1], {",", ".."}))
        if len(parts) != 2 or not path:
            raise ValueError("check this selected window at its original call site")
        (lo, mark), (hi, _) = parts
        if not hi and not lo:
            continue
        parent = src.text[path[0].start:path[-1].end]
        if not re.fullmatch(r"\w+(\.\w+)*", parent) or (not hi and computed):
            raise ValueError("save this window's parent and bounds before the call")
        first = hold(lo) if lo else "0"
        extent = f"{parent}.len"
        limit = hold(hi) if hi else extent
        # The draft checked reversed intervals while evaluating operands.
        if mark == ".." and first != "0":
            steps.append((f"guard {first} <= {limit}", 0, 0))
        if event["tested"] and hi:
            # The draft checked each byte conversion after both coordinates.
            # Overflow took the enclosing refusal before the local extent test.
            if units[windows - 1] == "cells":
                count = f"({limit} -% {first})" if mark == ".." and first != "0" else limit
                # Packed cells take at most eight bytes.
                for bound in (first, count):
                    if not bound.isdecimal() or int(bound) * 8 >= 2**64:
                        steps.append((f"guard {bound} <= 0xffffffffffffffff / {parent}.stride", 0, 0))
            if first.isdecimal() and limit.isdecimal():
                end = int(limit) if mark == ".." else int(first) + int(limit)
                if end < 2**64:
                    minimum[extent] = max(end, minimum.get(extent, 0))
                    continue
            if mark == ".." or first == "0":
                checks.append(f"{limit} <= {extent}")
            elif first == "1":
                checks.append(f"{limit} < {extent}")
            else:
                checks.extend((f"{first} <= {extent}", f"{limit} <= {extent} - {first}"))

    if windows != len(units):
        raise ValueError("locate the expanded windows before testing this call")
    checks.extend(f"{n} <= {extent}" for extent, n in minimum.items() if n)
    if not event["late"] and not last_copy and not checks:
        return
    valid = [" && ".join(dict.fromkeys(checks))] if checks else []
    plans = [(steps, moves, valid)]
    choices = ()
    if computed and frame and frame.copy_order:
        # An editing worker needs the original field at input zero.
        plans.append((steps[1:], moves[1:], valid))
        choices = [(site, rows, int(e["inputs"][0][0] == "place")) for site, rows, e in frame.calls]
    _stage(src, offset, suffix, plans, names, frame, choices)


def _instance(site, expansion):
    return site, tuple((tuple(pos), i, tuple(map(tuple, env))) for pos, (i, env) in expansion)


def _resident_orders(src):
    events = src.trace("resident_order")
    # Unrolling turns a written index into one literal per row.
    indices = {}
    for at, (site, expansion, slot, layout, (file, line, column)) in src.trace("resident_index"):
        if file == src.path and (token := src.token_at(src.offset(line, column))):
            end = src.text.index("}", token.end) + 1 if token.text == "{" else token.end
            indices.setdefault((at, _instance(site, expansion), slot), set()).add((src.text[token.start:end], layout))
    needed = {(at, i, parent, store, kind) for at, (_, (_, (_, _, rows, _))) in events
              for i, (parent, (kind, store, _)) in enumerate(rows) if kind != "valid"}
    for at, (site, (expansion, (active, simple, rows, roles))) in events:
        instance = _instance(site, expansion)
        observed = []
        for i, (parent, (kind, store, index)) in enumerate(rows):
            names = indices.get((at, instance, i), ())
            if index.isdecimal() and len(names) == 1:
                index, layout = next(iter(names))
                # If only some copies are in bounds, keep their common test.
                if kind == "valid" and (at, i, parent, store, layout) in needed:
                    kind = layout
            observed.append((kind, store, index, parent))
        yield at, (site, expansion, active, simple, observed, roles)


def _resident_stages(src):
    groups = {}
    for at, (site, expansion, active, simple, rows, roles) in _resident_orders(src):
        # Grouped operands may lose their separating space when a row
        # supplies a label or output. The checked site marks its boundary.
        for _, origin, _, _ in roles:
            if origin and origin[0] == src.path and (i := src.token_index.get(src.offset(*origin[1:]))):
                before, label = src.tokens[i - 1:i + 1]
                if before.text not in ("(", ",") and before.end < label.start:
                    src.separators.setdefault(label.start, "")
        event = simple, tuple(rows), tuple(map(tuple, roles))
        groups.setdefault(at, []).append((site, expansion, active, event))
    for at, uses in groups.items():
        needed = {e for _, _, active, e in uses if active}
        if needed:
            yield at, _residents, (at, [(site, rows, e if e in needed else None) for site, rows, _, e in uses])


def _residents(src, offset, group, args, suffix, names, _receiver, frame):
    at, uses = group
    # Valid rows may use a different worker. Calls without a resident
    # emit no selection at all. Neither should inherit another worker's edits.
    if frame:
        issued = {_instance(site, rows) for site, rows, _ in uses}
        uses.extend((site, rows, None) for site, rows, _ in frame.calls
                    if _instance(site, rows) not in issued)
    events = {}
    choices = [(site, rows, events.setdefault(e, len(events))) for site, rows, e in uses]
    sites = [at, *(arg[0].start for arg in args if arg and arg[0].text == "..")] if len(events) == 1 else []
    plans = [_resident_inputs(src, e, args, names, sites) if e else ([], [], []) for e in events]
    _stage(src, offset, suffix, plans, names, frame, choices if len(plans) > 1 else ())


def _resident_inputs(src, event, args, names, sites):
    simple, rows, roles = event
    if not simple:
        raise ValueError("handle missing residents before entry and keep or settle each untransferred input")
    steps, moves, coordinates = [], [], {}

    def save(tokens, base, name=None):
        a, b = tokens[0].start, tokens[-1].end
        if name is None:
            name = fresh(names, base)
            steps.append((f"{name} := ", a, b))
        moves.append((a, b, name))
        return name

    def root(store, parent, paths):
        if parent is None:
            return store
        return paths[parent] + (f".{store}" if store else "")

    paths = []
    for _, store, index, parent in rows:
        paths.append(f"{root(store, parent, paths)}[{index}]")

    # Bind by formal position. A separate read of the very same path
    # can refuse the caller before the resident's availability test.
    calls = src.worker_call_sites
    actuals = []
    for slot, labeled, row, kind in roles:
        if kind == "out":
            continue
        arg = args[slot] if isinstance(slot, int) else slot
        if labeled:
            if (src.path, arg[0].line, arg[0].column) != labeled:
                raise ValueError("locate the supplied label before staging its operand")
            arg = arg[next(i + 1 for i, t in enumerate(arg) if t.text == ":"):]
        call = row is None and not isinstance(arg, str) and any(t.start in calls for t in arg)
        actuals.append((row, kind, arg, call))
    last = max((i for i, (_, _, _, call) in enumerate(actuals) if call), default=-1)
    shared = {}
    for j, (row, kind, arg, call) in enumerate(actuals):
        if isinstance(arg, str):
            if row is not None:
                raise ValueError("spell out the forwarded resident and its captured index")
            elif kind == "read":
                places = [(at, value) for at in sites for value in src.forwarded_places.get((at, arg), ())]
                if len(places) != 1 or not places[0][1]:
                    raise ValueError("spell out the forwarded read before testing this resident")
                at, value = places[0]
                name = src.saved_fields[at, arg] = fresh(names, "arg")
                steps.append((f"{name} := {value}", 0, 0))
            elif kind == "value" and j < last:
                raise ValueError("preserve the forwarded input before evaluating a later argument")
            continue
        if row is None:
            text = "".join(t.text for t in arg)
            if call or kind == "read" or "[" in text:
                if arg[0].text in ("edit", "move"):
                    raise ValueError("preserve this argument's mode while testing the resident")
                save(arg, "arg")
                shared.clear()
            elif not re.fullmatch(r"[\w.]+", text) or (kind == "value" and j < last and not text.isdecimal()):
                raise ValueError("evaluate the arguments before checking the selected resident")
            continue
        place = arg[1:] if arg[0].text in ("edit", "&") else arg
        text = "".join(t.text for t in place)
        if text != paths[row] and not text.startswith(paths[row] + "."):
            raise ValueError("locate the resident and its captured index before testing this call")
        # A store keeps its first coordinate across edits. Other stores
        # can share that coordinate until an intervening operand runs.
        for k, token in enumerate(place):
            if token.text == "[":
                left = k + 1
            elif token.text == "]":
                path = "".join(t.text for t in place[:k + 1])
                index = "".join(t.text for t in place[left:k])
                if index.isdecimal() or (j > last and path not in coordinates):
                    continue
                previous = coordinates.get(path, shared.get(index))
                coordinates[path] = save(place[left:k], "coord", previous)
                if previous is None:
                    shared[index] = coordinates[path]

    checks, parents = [], []
    tables = {parent for kind, _, _, parent in rows if kind == "sparse"}
    for row, (kind, store, index, parent) in enumerate(rows):
        store = root(store, parent, parents)
        index = coordinates.get(paths[row], index)
        child = f"{store}[{index}]"
        if kind == "sparse":
            if "[" in store:
                raise ValueError("borrow this nested table before testing its occupied slots")
            if row in tables:
                child = fresh(names, "resident")
                checks.append(f"try slots.borrow({child}, {store}, {index})")
            else:
                checks.append(f"try slots.has({store}, {index})")
        elif kind == "dense":
            checks.append(f"{index} < {store}.len")
        elif kind == "cell":
            checks.append(f"{index} == 0")
        elif kind != "valid":
            raise ValueError("check the selected view element before testing this call")
        parents.append(child)
    return steps, moves, checks


def _stage(src, offset, suffix, plans, names, frame, choices):
    checks = any(checks for _, _, checks in plans)
    line, _ = src.position(offset)
    start = src.offset(line)
    prefix = src.text[start:offset].strip()
    margin = re.match(r"[ \t]*", src.text[start:]).group()

    stop = src.offset(line) + len(src.text[start:].split("\n", 1)[0])
    either = prefix in ("", "invoke") and suffix and suffix[0].text == "either"
    handler = None
    loop = not suffix and prefix.split() in (["while", "try"], ["while", "try", "invoke"])
    if loop:
        child = next(row for row in source_lines(src.text[stop:]) if row.partition("#")[0].strip())
        pad = re.match(r"[ \t]*", child).group()[len(margin):]
    elif checks and (prefix in ("if try", "if try invoke") or either):
        for row in source_lines(src.text[stop:]):
            code = row.partition("#")[0].rstrip()
            if code and not row.startswith(margin + " "):
                if code == margin + "else":
                    # Enter the same refusal arm before or after the call.
                    handler = fresh(names, "unavailable")
                    if frame:
                        handler = frame.label(src, offset, handler, names)
                    end = stop + len(row.rstrip("\n"))
                    src.replace(end, end, "\n" + margin + "  " + handler + ":")
                elif code.startswith(margin + "else "):
                    raise ValueError("send a failed selection to this test's else arm")
                break
            stop += len(row)
    elif checks:
        match [t.text for t in suffix]:
            case ["else", label, *_] | ["->", _, ",", label] if prefix in ("", "invoke"):
                handler = label
            case _:
                raise ValueError("preserve the local refusal continuation for a failed selection")
    elif prefix not in ("", "invoke", "return", "if try", "if !try"):
        if not re.fullmatch(r"\w+(\s*,\s*\w+)*\s*:?=", prefix):
            raise ValueError("stage the editing expression before this call")

    # Keep the following newline and comments outside an enclosing static branch.
    stop = src.tokens[src.index_at(stop) - 1].end
    # Render inside enclosing rewrites, such as a method expanded to a direct call.
    lifted, active = {}, {}
    spans = dict.fromkeys((a, b) for _, moves, _ in plans for a, b, _ in moves)
    for a, b in spans:
        def move(render, span=(a, b)):
            lifted[span] = render(*span)
            return active.get(span, lifted[span])
        src.replace(a, b, move, order=-1)

    def replacement(render, choice=0):
        nonlocal active
        steps, moves, checks = plans[choice]
        active = {(a, b): name for a, b, name in moves}
        body = render(start, stop)
        if not steps and not checks:
            return body
        before = [margin + text + lifted.get((a, b), "") for text, a, b in steps]
        if loop:
            for check in checks:
                condition = check if check.startswith("try ") else f"({check})"
                before.append(margin + "if !" + condition + " break")
            before.append(margin + "if !" + body.split(None, 1)[1])
            before.append(margin + pad + "break")
            return margin + "while true\n" + indent("\n".join(before), pad)
        if handler is None:
            for condition in reversed(checks):
                body = margin + "if " + condition + "\n" + indent(body, "  ")
        else:
            for condition in checks:
                guard = condition[4:] if condition.startswith("try ") else "guard " + condition
                before.append(margin + guard + " else " + handler)
        return "\n".join([*before, body])

    if choices:
        span = start + len(margin), stop
        select_receiver(src, span, choices, lambda render, n: replacement(render, n).removeprefix(margin))
    else:
        src.replace(start, stop, replacement)


def rewrite(src):
    for at, word in src.trace("window_rebound"):
        src.review(at, f"draft 491 used the inner {word!r} for a saved window coordinate. "
                       "Use that place explicitly or rename the inner binding.")
    for at, (word, (seen, stored)) in src.trace("window_stride"):
        src.review(at, f"draft 491 used {seen}-byte units for a window on {word!r}. "
                       f"Its cells are {stored} bytes wide. Select the intended byte range or rename the inner binding.")
    events = [(at, _rewrite, e) for at, e in src.trace("call_order")]
    covered = {}
    for at, stage, group in _resident_stages(src):
        events.append((at, stage, group))
        covered[at] = {_instance(site, rows) for site, rows, plan in group[1] if plan}
    if not events:
        return
    receivers = {at: method.partition("<")[0] for at, (method, *_) in src.trace("methods")}
    receivers.update(src.supplied_methods)
    forwards = {at: roles for at, (kind, roles) in src.trace("forwarding") if kind in ("mixed", "fields")}
    names = src.spellings.copy()
    frames = _test_frames(src, events)
    seen = {}
    for offset, stage, event in sorted(events, key=lambda e: e[0]):
        at = offset
        frame = frames.get(at)
        # The resident plan already lifts the editing operands. Frame
        # places are still read at dispatch, including forwarded ones.
        if stage is _rewrite and at in covered and event["late"] and not event["tested"]:
            if all(k in ("place", "selected", "value") for k, _ in event["inputs"]) and (
                not frame or all(not order or _instance(site, rows) in covered[at] for site, rows, order in frame.calls)
            ):
                continue
        if stage is _rewrite and frame and frame.copy_order:
            event = frame.copy_order
        inline = stage is _rewrite and not event["late"] and not event["tested"] and at in src.direct_receivers
        if at in seen and not (inline and at in src.receiver_copies):
            if seen[at] != event:
                src.review(at, "expanded calls need different argument snapshots")
            continue
        seen[at] = event
        row = src.rows.get(src.position(at)[0], ())
        try:
            i = next(j for j, token in enumerate(row) if token.start >= at)
            receiver = None
            if method := receivers.get(at):
                site = receiver_call(row, i, method)
                if not site:
                    raise ValueError("write the receiver as the first argument of this call")
                begin, member, i = site
                receiver = row[begin:member - 1]
                at = row[begin].start
            args, suffix = _arguments(row[i:], src.separators)
            if receiver:
                args = [receiver, *args] if args != [[]] else [receiver]
            if stage is _rewrite:
                args = _expanded(args, forwards)
                # A full receiver frame also names the output places.
                if offset in src.physical_receivers:
                    args = args[:len(event["inputs"])]
            if inline:
                fields = src.receiver_copies.setdefault(offset, {})
                for j, (kind, _) in enumerate(event["inputs"][1:], 1):
                    if kind != "snapshot":
                        continue
                    tokens, forwarded = args[j]
                    if forwarded:
                        raise ValueError("supply the field to copy explicitly")
                    tokens = _unlabel(src, tokens)
                    fields[j] = tokens[0].start, tokens[-1].end
            else:
                stage(src, at, event, args, suffix, names, receiver, frame)
        except (IndexError, StopIteration):
            src.review(at, "locate each computed operand before this call")
        except ValueError as error:
            src.review(at, str(error))
