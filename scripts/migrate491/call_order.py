"""Preserve draft late reads and locally handled selection failures."""
from dataclasses import dataclass
import re

from .calls import call_arguments, operands_at
from .edits import indent, split_tokens
from .substitutions import chain_end, next_arm
from .names import type_names
from .methods import receiver_call, select_receiver
from .values import fresh


def _field_source(arg):
    return "".join(t.text for t in arg[1:] if t.text != "..")


def _expanded(args, forwards):
    """Pair each draft input with its written override or the field range supplying it."""
    pending = iter(args)
    written = []
    for arg in pending:
        roles = forwards.get(arg[0].start) if arg and arg[0].text == ".." else None
        if roles is None:
            written.append((arg, None))
            continue
        root = _field_source(arg)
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
    for at, (site, (_, rows, _, _, order)) in src.trace("worker_access"):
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


def _unlabel(src, tokens, labeled=False):
    if labeled or (tokens and tokens[0].start in src.order_labels):
        return tokens[next(i + 1 for i, t in enumerate(tokens) if t.text == ":"):]
    if tokens and (prefix := src.receiver_prefixes.get(tokens[0].start)):
        return [t for t in tokens if t.start >= prefix[0]]
    return tokens


def _saved_input(src, name, ty, span, convert=False):
    if ty:
        src.bindings["used"].extend(type_names(ty))
        name += ":" + ty
    prefix, suffix = ("word(", ")") if convert else ("", "")
    return f"{name} := {prefix}", span, suffix


def _rewrite(src, event, args, names, receiver, frame):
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
        name = fresh()
        if plain:
            bounds[plain] = name
        else:
            bounds.clear()
        steps.append(_saved_input(src, name, ty, (a, b)))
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
            steps.append((f"{name} := {expression}", None, ""))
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
            steps.append((f"guard {first} <= {limit}", None, ""))
        if event["tested"] and hi:
            # The draft checked each byte conversion after both coordinates.
            # Overflow took the enclosing refusal before the local extent test.
            if units[windows - 1] == "cells":
                count = f"({limit} -% {first})" if mark == ".." and first != "0" else limit
                # Packed cells take at most eight bytes.
                for bound in (first, count):
                    if not bound.isdecimal() or int(bound) * 8 >= 2**64:
                        steps.append((f"guard {bound} <= 0xffffffffffffffff / {parent}.stride", None, ""))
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
    return plans, choices


def _instance(site, expansion):
    return site, tuple((tuple(pos), i, tuple(map(tuple, env))) for pos, (i, env) in expansion)


def _indices(tokens):
    depth = 0
    for i, t in enumerate(tokens):
        if t.text == "[":
            if not depth:
                start = i + 1
            depth += 1
        if t.text == "]":
            depth -= 1
            if not depth:
                yield start, i


@dataclass(frozen=True)
class _Resident:
    kind: str
    store: str
    index: str
    parent: int | None
    coordinate: tuple | None
    owner: tuple | None


def _place_sites(src):
    """Find the declaration of a captured index or a shadowed collection."""
    spans = {}
    for kind in ("place_input", "place_index", "place_owner"):
        for at, (proc, slot) in src.trace(kind):
            row = src.rows[src.position(at)[0]]
            if row[0].text != "place":
                continue
            head = row[0].start
            row = next((item for item, _ in split_tokens(row[1:], {","})
                        if item and item[0].start <= at < item[-1].end), ())
            if kind == "place_owner":
                owner, _ = slot
                slot = "#" + owner
                left = next((i + 1 for i, t in enumerate(row) if t.text == "="), 0)
                right = next((i for i, t in enumerate(row) if t.text == "["), 0)
                if right <= left:
                    continue
            else:
                bounds = next(((i, j) for i, j in _indices(row) if row[i].start <= at < row[j].start), None)
                if not bounds:
                    continue
                left, right = bounds
            span = head, row[left].start, row[right - 1].end, "owner" if kind == "place_owner" else "coord"
            spans.setdefault((proc, slot), {})[span] = kind

    def locate(proc, slot, at):
        choices = spans.get((proc, slot), {})
        if len(choices) <= 1:
            return next(iter(choices), None)
        # An input or whole owner can appear in several declarations.
        # Reuse a binding whose scope still includes the call.
        if "place_index" in choices.values():
            return None
        stop = src.position(at)[0]
        for span in sorted(choices):
            line, column = src.position(span[0])
            if line < stop and all(row[0].column >= column
                                   for n in range(line + 1, stop + 1) if (row := src.rows.get(n))):
                return span

    return locate


def _shared_rows(items, aliases, names):
    """Keep each shared grant even when a sibling's index needs its own
    statement. Match the physical row in every observed expansion."""
    groups = {}
    for item, root in items:
        paths = [path for t in item for path in aliases.get(t.start, ())]
        picks = list(_indices(item))
        if not paths or any(path.count("]") < len(picks) for path in paths):
            continue
        for n, (_, end) in enumerate(picks):
            key = tuple(path.rsplit("]", len(picks) - n)[0] for path in paths)
            spelling = tuple(t.text for t in item[root:end + 1])
            groups.setdefault((key, spelling), []).append((item[0].start, item[end].end))
    # If the same siblings share several consecutive indices, name
    # only their deepest common row.
    shared = {tuple(at for at, _ in uses): uses for uses in groups.values() if len(uses) > 1}
    for uses in shared.values():
        name = fresh(names, "row")
        for i, (_, end) in enumerate(uses):
            yield end, end, "row" if i == 0 else "reuse", name


def _stage_places(src, saved, names):
    """Snapshot in binding order. Earlier siblings may edit an index
    or supply a place used to compute it."""
    if not saved:
        return
    declarations, aliases = {}, {}
    for (at, a, b, role), name in saved.items():
        declarations.setdefault(at, []).append((a, b, role, name))
    for at, (_, _, path) in src.trace("frame_alias"):
        aliases.setdefault(at, []).append(path)
    for at, edits in declarations.items():
        line, _ = src.position(at)
        row = src.rows[line]
        nl = "\n" + src.text[src.offset(line):at]
        items = [(item, next((i + 1 for i, t in enumerate(item) if t.text == "="), 0))
                 for item, _ in split_tokens(row[1:], {","}) if item]
        if len(items) > 1:
            edits.extend(_shared_rows(items, aliases, names))
        edits.sort()
        start = at
        for item, root in items:
            first, lo, hi = item[0].start, item[root].start, item[-1].end
            cuts = [e for e in edits if lo <= e[0] <= hi]
            prefix = "" if start == at else nl

            def bind(render, first=first, lo=lo, hi=hi, cuts=cuts, prefix=prefix, nl=nl):
                target = render(first, lo)
                before, body = [], []
                for a, b, role, name in cuts:
                    body.append(render(lo, a))
                    if role in ("row", "reuse"):
                        if role == "row":
                            before.append(f"place {name} = " + "".join(body))
                        body = [name]
                    else:
                        head = f"place {name} = " if role == "owner" else f"{name} := "
                        before.append(head + render(a, b))
                        body.append(name)
                    lo = b
                body.append(render(lo, hi))
                return prefix + nl.join([*before, "place " + target + "".join(body)])

            if cuts:
                src.replace(start, hi, bind)
            start = hi


def _resident_orders(src):
    events = src.trace("resident_order")
    if not events:
        return
    locate = _place_sites(src)
    # Unrolling turns a written index into one literal per row.
    # An alias instead locates its synthesized literal at the call.
    indices = {}
    for at, (site, expansion, slot, layout, (file, line, column)) in src.trace("resident_index"):
        if file == src.path and (token := src.token_at(src.offset(line, column))) and token.start != at:
            end = src.text.index("}", token.end) + 1 if token.text == "{" else token.end
            indices.setdefault((at, _instance(site, expansion), slot), set()).add((src.text[token.start:end], layout))
    needed = {(at, i, parent, store, kind) for at, (_, (_, (_, _, rows, _, _))) in events
              for i, (parent, (kind, store, _)) in enumerate(rows) if kind != "valid"}
    for at, (site, (expansion, (active, simple, rows, roles, proc))) in events:
        instance = _instance(site, expansion)
        observed = []
        for i, (parent, (kind, store, index)) in enumerate(rows):
            names = indices.get((at, instance, i), ())
            if index.isdecimal() and len(names) == 1:
                index, layout = next(iter(names))
                # If only some copies are in bounds, keep their common test.
                if kind == "valid" and (at, i, parent, store, layout) in needed:
                    kind = layout
            observed.append(_Resident(kind, store, index, parent, locate(proc, index, at), locate(proc, store, at)))
        yield at, (site, expansion, active, simple, observed, roles)


def _resident_stages(src, saved, pending):
    groups = {}
    for at, (site, expansion, active, simple, rows, roles) in _resident_orders(src):
        # Grouped operands may lose their separating space when a row
        # supplies a label or output. The checked site marks its boundary.
        for _, origin, *_ in roles:
            if origin and origin[0] == src.path and (i := src.token_index.get(src.offset(*origin[1:]))):
                before, label = src.tokens[i - 1:i + 1]
                if before.text not in ("(", ",") and before.end < label.start:
                    src.separators.setdefault(label.start, "")
        active = active or (simple and (at, _instance(site, expansion)) in pending)
        event = simple, tuple(rows), tuple(map(tuple, roles))
        groups.setdefault(at, []).append((site, expansion, active, event))
    for at, uses in groups.items():
        needed = {e for _, _, active, e in uses if active}
        # A range can bind different defaulted roles even on valid rows.
        ranges = {e for _, _, _, e in uses if e[0] and any(isinstance(r[0], str) for r in e[2])}
        if len(ranges) > 1:
            needed.update(ranges)
        if needed:
            uses = [(site, rows, e if e in needed else None) for site, rows, _, e in uses]
            for site, rows, plan in uses:
                if plan:
                    pending.pop((at, _instance(site, rows)), None)
            yield at, _residents, (at, uses, saved)


def _residents(src, group, args, names, parens, frame):
    at, uses, saved = group
    # Valid rows may use a different worker. Calls without a resident
    # emit no selection at all. Neither should inherit another worker's edits.
    if frame:
        issued = {_instance(site, rows) for site, rows, _ in uses}
        uses.extend((site, rows, None) for site, rows, _ in frame.calls
                    if _instance(site, rows) not in issued)
    events = {}
    choices = [(site, rows, events.setdefault(e, len(events))) for site, rows, e in uses]
    sites = {a[0].start: a for a in args if a and a[0].text == ".."}
    # Physical forwarding reports the target, lexical forwarding the range.
    sites[at] = next((gap for gap in sites.values() if len(gap) == 1), ())
    syntax = ", {}: {}" if parens else " {}:{}"
    plans = [_resident_inputs(src, e, args, names, sites, saved, events, syntax)
             if e else ([], [], []) for e in events]
    return plans, choices if len(plans) > 1 else ()


def _resident_inputs(src, event, args, names, sites, saved, events, syntax):
    simple, rows, roles = event
    if not simple:
        raise ValueError("handle missing residents before entry and keep or settle each untransferred input")
    steps, moves, coordinates, overrides = [], [], {}, {}

    def save(tokens, base, name=None, convert=False, hint=None):
        a, b = tokens[0].start, tokens[-1].end
        if name is None:
            name = fresh(names, base)
            steps.append(_saved_input(src, name, hint, (a, b), convert))
        moves.append((a, b, name))
        return name

    def declared(span):
        if span not in saved:
            saved[span] = fresh(names, span[-1])
        return saved[span]

    # Bind by formal position. A separate read of the very same path
    # can refuse the caller before the resident's availability test.
    calls = src.worker_call_sites
    actuals = []
    for slot, labeled, row, kind, hint in roles:
        if kind == "out":
            continue
        arg = args[slot] if isinstance(slot, int) else slot
        if labeled:
            if (src.path, arg[0].line, arg[0].column) != labeled:
                raise ValueError("locate the supplied label before staging its operand")
            arg = _unlabel(src, arg, labeled=True)
        call = not isinstance(arg, str) and any(t.start in calls for t in arg)
        actuals.append((row, kind, arg, hint, call))
    last = max((i for i, (*_, call) in enumerate(actuals) if call), default=-1)
    shared = {}
    previous_end = 0
    for j, (row, kind, arg, hint, call) in enumerate(actuals):
        if not isinstance(arg, str):
            previous_end = arg[-1].end
        elif row is None:
            sources = set()
            explicit = False
            for at, gap in sites.items():
                root = _field_source(gap)
                for value in src.forwarded_places.get((at, arg), ()):
                    explicit |= bool(value)
                    sources.add((at, value or (f"{root}.{arg}" if root else arg)))
            if kind != "read" and not (explicit and len(events) > 1 and None not in events):
                continue
            if len(sources) != 1:
                raise ValueError("spell out the forwarded input before testing this resident")
            at, value = sources.pop()
            name = value
            if kind == "read":
                name = fresh(names, "arg")
                steps.append((f"{name} := {value}", None, ""))
            if (gap := sites[at]) and (not explicit or None not in events):
                # The declaration order and defaulted roles can differ by arm.
                end = max(gap[-1].end, previous_end)
                overrides[end] = overrides.get(end, "") + syntax.format(arg, name)
                if explicit:
                    src.saved_fields[at, arg] = None
            elif len(events) == 1:
                src.saved_fields[at, arg] = name
            else:
                raise ValueError("spell out the forwarded read before testing this resident")
            continue
        if row is None:
            if call or kind in ("read", "computed") or any(t.text == "[" for t in arg):
                if arg[0].text in ("edit", "move"):
                    raise ValueError("preserve this argument's mode while testing the resident")
                save(arg, "arg", hint=hint)
                shared.clear()
            continue
        # Each written selector supplies the corresponding child coordinate.
        # A named place can replace the parent, or the entire selection.
        place = () if isinstance(arg, str) else arg
        picks = []
        for left, stop in reversed(list(_indices(place))):
            tokens = place[left:stop]
            index = "".join(t.text for t in tokens)
            if row is None or (rows[row].index and index.strip("()") != rows[row].index):
                raise ValueError("locate the resident and its captured index before testing this call")
            picks.append((row, rows[row].index, tokens))
            row = rows[row].parent
        while row is not None:
            r = rows[row]
            if r.coordinate:
                coordinates[row] = declared(r.coordinate)
            elif not r.index.isdecimal():
                raise ValueError("write the selected place's saved coordinate before testing this call")
            row = r.parent
        # A store keeps its first coordinate across edits. Other stores
        # can share that coordinate until an intervening operand runs.
        for row, index, tokens in reversed(picks):
            if not index:
                # The draft evaluated a computed index once in its formal
                # position. It may read a missing item or edit another index.
                coordinates[row] = save(tokens, "coord", coordinates.get(row), convert=True)
                shared.clear()
                continue
            if index.isdecimal() or (j > last and row not in coordinates):
                continue
            previous = coordinates.get(row, shared.get(index))
            coordinates[row] = save(tokens, "coord", previous)
            if previous is None:
                shared[index] = coordinates[row]

    moves.extend((at, at, text) for at, text in overrides.items())
    checks, parents = [], []
    tables = {r.parent for r in rows if r.kind == "sparse"}
    for row, r in enumerate(rows):
        kind, store = r.kind, r.store
        if store.startswith("#"):
            if not r.owner:
                raise ValueError("give the outer collection its own place name before testing this call")
            store = declared(r.owner)
        if r.parent is not None:
            store = parents[r.parent] + (f".{store}" if store else "")
        index = coordinates.get(row, r.index)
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


def _nest_else(src, row):
    # Keep any staged calls and the rest of this chain inside the else.
    margin = src.text[src.offset(row[0].line):row[0].start]
    start, arm = row[0].end, row[1].start
    stop = chain_end(src, row)

    def block(render):
        label = render(start, arm).rstrip()
        return label + "\n" + indent(margin + render(arm, stop), "  ")

    src.replace(start, stop, block)


def _stage(src, offset, suffix, names, frame, nested, plans, choices):
    checks = any(checks for _, _, checks in plans)
    line = src.position(offset)[0]
    row = src.rows[line]
    start, stop = src.offset(line), row[-1].end
    margin = src.text[start:row[0].start]
    chained = row[0].text == "else" and row[1].text == "if"
    if chained:
        nested.add(line)
        start = row[1].start
    head = (t.text for t in row if start <= t.start < offset)
    prefix = " ".join(head).removesuffix(" invoke")
    either = prefix in ("", "invoke") and suffix and suffix[0].text == "either"

    def indentation(at):
        child = src.tokens[src.index_at(at)]
        return src.text[src.offset(child.line):child.start]

    def unavailable(arm, tail):
        # The extent test and the worker both enter the same refusal arm.
        label = fresh(names, "unavailable")
        if frame:
            label = frame.label(src, offset, label, names)
        if tail:
            first = tail[1] if tail[0].text == "then" else tail[0]
            if arm[0].text == "else" and first.text == "if":
                nested.add(first.line)
            inner = margin + "  "
            src.replace(arm[-len(tail) - 1].end, first.start, f"\n{inner}{label}:\n{inner}")
        else:
            at = src.text.index("\n", arm[-1].end)
            src.replace(at, at, f"\n{indentation(at)}{label}:")
        return label

    handler = None
    loop = not suffix and prefix in ("while try", "while ! try")
    if loop:
        pad = indentation(stop)[len(margin):]
    elif checks and prefix == "if ! try":
        handler = unavailable(row, suffix)
    elif checks and (prefix == "if try" or either):
        stop, other = next_arm(src, row)
        if other:
            handler = unavailable(other, other[1:])
    elif checks:
        match [t.text for t in suffix]:
            case ["else", label, *_] | ["->", _, ",", label] if prefix in ("", "invoke"):
                handler = label
            case _:
                raise ValueError("preserve the local refusal continuation for a failed selection")
    elif prefix not in ("", "invoke", "return", "if try", "if ! try"):
        if not re.fullmatch(r"\w+(\s*,\s*\w+)*\s*:?=", prefix):
            raise ValueError("stage the editing expression before this call")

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
        if chained:
            body = margin + body
        before = [margin + head + lifted.get(span, "") + tail for head, span, tail in steps]
        if loop:
            test = body.lstrip().removeprefix("while").lstrip()
            # A negative test breaks only after the worker succeeds.
            if test.startswith("!"):
                test = test[1:].lstrip()
            else:
                for check in checks:
                    condition = check if check.startswith("try ") else f"({check})"
                    before.append(margin + "if !" + condition + " break")
                test = "!" + test
                checks = ()
            body = margin + "if " + test + "\n" + margin + pad + "break"
        if handler is None:
            for condition in reversed(checks):
                body = margin + "if " + condition + "\n" + indent(body, "  ")
        else:
            for condition in checks:
                guard = condition[4:] if condition.startswith("try ") else "guard " + condition
                before.append(margin + guard + " else " + handler)
        staged = "\n".join([*before, body])
        if loop:
            return margin + "while true\n" + indent(staged, pad)
        return staged.removeprefix(margin) if chained else staged

    if choices:
        span = start if chained else row[0].start, stop
        select_receiver(src, span, choices, lambda render, n: replacement(render, n).removeprefix(margin))
    else:
        src.replace(start, stop, replacement)


def _arguments(src, at, receivers, separators):
    row = src.rows.get(src.position(at)[0], ())
    i = next(j for j, token in enumerate(row) if token.start >= at)
    receiver = None
    if method := receivers.get(at):
        site = receiver_call(row, i, method)
        if not site:
            raise ValueError("write the receiver as the first argument of this call")
        begin, member, i = site
        receiver = row[begin:member - 1]
        at = row[begin].start
    else:
        target = row[i + 1] if row[i].text == "invoke" else row[i]
        i = operands_at(src, target.start) - src.index_at(row[0].start)
    args, end = call_arguments(row, i, separators)
    suffix = row[end:]
    if receiver:
        args.insert(0, receiver)
    return at, args, receiver, suffix, i < len(row) and row[i].text == "("


def _separate_windows(src, receivers, separators):
    """Keep a separately selected array at its original operand position."""
    for at, reads in src.separate_windows.items():
        if reads == "writeback":
            src.review(at, "draft 491 skipped the window writeback on fault. "
                           "Pass the whole field with edit and cut the window inside the worker.")
            continue
        if reads == "live":
            src.review(at, "draft 491 lent the original array across another edit. "
                           "Save the index and check the row before the edit. Read that row's updated array afterward.")
            continue
        try:
            _, args, _, _, _ = _arguments(src, at, receivers, separators)
            for slot, (labeled, tag) in reads:
                if slot is None:
                    raise ValueError("supply the selected array explicitly")
                tokens = _unlabel(src, args[slot], labeled)
                if tokens[-1].text == "]":
                    start, _ = list(_indices(tokens))[-1]
                    tokens = tokens[:start - 1]
                elif not tag:
                    raise ValueError("write the window on the selected array explicitly")
                if tag:
                    if len(tokens) < 3 or tokens[-2].text != "." or tokens[-1].text != tag:
                        raise ValueError("name the array before its packed projection")
                    tokens = tokens[:-2]
                a, b = tokens[0].start, tokens[-1].end
                src.replace(a, b, lambda render, a=a, b=b: f"{src.receiver_value}({render(a, b)})?")
        except (IndexError, StopIteration):
            src.review(at, "locate the original array before the indexed edit")
        except ValueError as error:
            src.review(at, str(error))


def rewrite(src):
    for at, word in src.trace("window_rebound"):
        src.review(at, f"draft 491 used the inner {word!r} for a saved window coordinate. "
                       "Use that place explicitly or rename the inner binding.")
    for at, (word, (seen, stored)) in src.trace("window_stride"):
        src.review(at, f"draft 491 used {seen}-byte units for a window on {word!r}. "
                       f"Its cells are {stored} bytes wide. Select the intended byte range or rename the inner binding.")
    # Residents can stage the bound arguments of the same call, even if
    # every index is in bounds. Windows still need their own extent test.
    events, pending = [], {}
    for at, (site, (_, rows, _, _, order)) in src.trace("worker_access"):
        if not order:
            continue
        if any(k == "window" for k, _ in order["inputs"]):
            events.append((at, _rewrite, order))
        else:
            pending.setdefault((at, _instance(site, rows)), []).append(order)
    saved = {}
    events.extend(_resident_stages(src, saved, pending))
    events.extend((at, _rewrite, e) for (at, _), orders in pending.items() for e in orders)
    if not events and not src.separate_windows:
        return
    receivers = {at: method.partition("<")[0] for at, (method, *_) in src.trace("methods")}
    receivers.update(src.supplied_methods)
    forwards = {at: roles for at, (kind, roles) in src.trace("forwarding") if kind in ("mixed", "fields")}
    names = src.spellings.copy()
    frames = _test_frames(src, events)
    nested = set()
    separators = src.separators.keys() | src.receiver_prefixes.keys() | src.order_labels
    _separate_windows(src, receivers, separators)
    seen = {}
    for offset, stage, event in sorted(events, key=lambda e: e[0]):
        at = offset
        frame = frames.get(at)
        if stage is _rewrite and frame and frame.copy_order:
            event = frame.copy_order
        inline = stage is _rewrite and not event["late"] and not event["tested"] and at in src.direct_receivers
        if at in seen and not (inline and at in src.receiver_copies):
            if seen[at] != event:
                src.review(at, "expanded calls need different argument snapshots")
            continue
        seen[at] = event
        try:
            at, args, receiver, suffix, parens = _arguments(src, at, receivers, separators)
            if stage is _residents:
                planned = _residents(src, event, args, names, parens, frame)
            else:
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
                    continue
                planned = _rewrite(src, event, args, names, receiver, frame)
            if planned:
                _stage(src, at, suffix, names, frame, nested, *planned)
        except (IndexError, StopIteration):
            src.review(at, "locate each computed operand before this call")
        except ValueError as error:
            src.review(at, str(error))
    # A frame with several layouts already nests each arm in its own static test.
    for line in sorted(nested.difference(src.frame_variants.values())):
        _nest_else(src, src.rows[line])
    _stage_places(src, saved, names)
