"""Preserve the draft reader's choice of calls, comparisons and tuple writes."""
from bisect import bisect_left
from collections import defaultdict
from functools import cached_property
from itertools import pairwise
import re

from .assignments import local_sites
from .products import name_end
from .signatures import declaration_name, headers
from .templates import NAME, expand_name


class WorkerBindings:
    """Resolve checked names and unique workers in unselected family arms."""

    def __init__(self, files, families):
        self.families = families
        self.origins = {src: dict(src.bindings["origins"]) for src in files.values()}

    @cached_property
    def generated(self):
        return {(src, p["name"]): self.families[p["location"]]
                for src in self.origins for p in src.procedures if p["location"] in self.families}

    def scopes(self, src, site):
        if (family := self.families.get(site)) and family.instances:
            for _, caller, env, _ in family.instances:
                yield caller, env
        else:
            yield src, {}

    @cached_property
    def sites(self):
        sites = defaultdict(set)
        for src in self.origins:
            for h in headers(src):
                if h.kind == "proc":
                    site = f"{src.path}:{h.tokens[0].line}"
                    for scope, env in self.scopes(src, site):
                        sites[str(scope.path), expand_name(h.name, env)[1]].add(site)
        return {key: next(iter(group)) for key, group in sites.items() if len(group) == 1}

    def site(self, src, name):
        origin = self.origins[src].get(name, str(src.path))
        return self.sites.get((origin, name))

    def from_caller(self, src, provider, family, name, target=None):
        if src is provider:
            return False
        origin = self.origins[src].get(name)
        home = self.generated.get((src, target or name))
        if origin is None and target is None and (site := self.site(src, name)):
            # Both the call and the importer's declaration can be skipped.
            origin, home = str(src.path), self.families.get(site)
        declared = self.origins[provider]
        if origin is None or origin == declared.get(name):
            return False
        return family is None or home is not family or name in declared or name in family.default_names


def skipped_target_indices(row):
    """Locate worker names in an unselected storage call."""
    def following(i):
        return bisect_left(row, name_end(row[i:]), key=lambda t: t.start)

    op = row[0].text.partition(".")[0]
    first = following(0)
    if op == "parallel":
        starts = [first, *(i + 1 for i, t in enumerate(row) if t.text == "|")]
        starts = [i + (row[i].text == "invoke") for i in starts if i < len(row)]
    elif op == "fork" and first < len(row):
        starts = [first, following(first)]
    elif op in {"invoke", "tail", "call"}:
        starts = [first]
    else:
        return
    for i in starts:
        if i < len(row):
            yield i


def frame_calls(src):
    """Locate storage operands in checked and skipped calls, excluding infix remainders."""
    ts = src.tokens
    sites = list(src.trace("frame_operands"))
    sites.extend((row[0].line, None) for _, row in src.skipped_calls)
    for line, words in sites:
        positions = list(src.call_positions(line))
        flat = not any(depth for _, depth in positions)
        markers = [i for i, depth in positions
                   if ts[i].text == "%" and ts[i] not in src.frame_masks
                   and (flat or depth and ts[i - 1].text in {"(", ",", ":"})]
        yield line, words, markers


CUT_MARKER = re.compile(rf"({NAME.pattern})[ \t]*")
FRAME = re.compile(rf"%\s*(?P<frame>{NAME.pattern})(?:\s*(?P<suffix>\.\s*(?P<state>{NAME.pattern})))?")


def staged_frame(src, i):
    """The draft joined the two physical slots neighboring a standalone arrow."""
    ts = src.tokens
    hit = FRAME.match(src.text, ts[i].start)
    if not hit:
        return False
    end = src.index_at(hit.end())
    return any([t.text for t in ts[j:j + 3]] == [",", "=>", ","] for j in (i - 3, end))


def _bindings_at(src, line):
    yield from (env for _, _, env in src.frame_rows.get(line, ()))
    yield from src.expanded_bindings[line].values()


def _frame_operands(src):
    """Strip states from expanded storage groups and their literal counterparts in skipped calls."""
    for line, words, markers in frame_calls(src):
        hits = [hit for i in markers if (hit := FRAME.match(src.text, src.tokens[i].start)) and hit["suffix"]]

        def matches(bindings):
            def word(h):
                return f"%{expand_name(h['frame'], bindings)[1]}.{expand_name(h['state'], bindings)[1]}"
            # The reader emits one event per call. An inline branch can call twice.
            return set(words).issubset(map(word, hits))

        if words is None or matches({}) or any(map(matches, _bindings_at(src, line))):
            for h in hits:
                src.replace(*h.span("suffix"), "")
        else:
            src.review(src.offset(line), "omit states from the generated frame operands " + ", ".join(words))


def _direct_markers(src):
    """A direct or fork cut spells its places or explicitly requests zero places."""
    sites = list(src.trace("direct_marker"))
    # The draft also observed markers produced by dormant family inputs.
    expanded = {line for line, (_, words) in src.trace("inactive_worker")
                if (words[3:4] if words[0] == "fork" else words[2:3]) == ["with"]}
    for _, row in src.skipped_calls:
        head = row[0]
        text = head.text + src.text[head.end:row[-1].end]
        site = re.match(r"(?:call(?:\.isolated|\.permit\[.*?\])?|tail|fork\s+\S+)\s+\S+\s+(\S+)(?:\s|$)", text)
        if site and (site[1] == "with" or head.line in expanded):
            fork = head.text == "fork"
            stop = "->" if fork else r"->|else|\?"
            args = re.split(rf"\s(?:{stop})(?:\s|$)", text[site.end(1):])[0].split()
            if args[:1] != ["=>"]:
                offset = head.end - len(head.text) + site.start(1)
                sites.append((offset, (fork, all(w.startswith("@") for w in args))))
    for offset, (fork, empty) in sites:
        hit = CUT_MARKER.match(src.text, offset)
        if not hit or (not fork and hit[1] != "with"):
            src.review(offset, "replace the generated call marker with '-' or list the places directly")
        elif empty:
            src.replace(offset, hit.end(1), "-")
        else:
            src.replace(offset, hit.end(), "")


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
        inputs = any(a.text in env or b.text in env for env in src.expanded_bindings[a.line].values())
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
        if (i := src.token_index.get(pos)) is None:
            continue
        j = i
        while name and j < len(ts) and name.startswith(word := ts[j].text.strip("`")):
            name = name[len(word):]
            j += 1
        if not name and j > i + 1:
            _whole_names(src, ts[i:j])
    return {pos + len(declaration_name(ts, src.token_index[pos])) for pos in names & src.token_index.keys()}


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


def call_arguments(ts, i, separators=()):
    """Return the written operands and the first token after the call."""
    args = []
    parens = i < len(ts) and ts[i].text == "("
    stops = (")",) if parens else ("?", "else", "->", "either", ";")
    start = i + parens
    depth = 0
    for j in range(start, len(ts)):
        t = ts[j]
        if not depth:
            if t.text in stops or (not parens and t.line != ts[i].line):
                if j > start:
                    args.append(ts[start:j])
                return args, j + parens
            if t.text == ",":
                args.append(ts[start:j])
                start = j + 1
            elif j > start and (t.start in separators if parens else
                                t.start > ts[j - 1].end and t.text != ":" and ts[j - 1].text not in (":", "edit", "move")):
                args.append(ts[start:j])
                start = j
        depth += (t.text in ("(", "[")) - (t.text in (")", "]"))
    if start < len(ts):
        args.append(ts[start:])
    return args, len(ts)


def operands_at(src, offset):
    ts = src.tokens

    def after(index):
        if index < len(ts) and (name := NAME.match(src.text, ts[index].start)):
            return src.index_at(name.end())
        return index + 1

    i = after(src.index_at(offset))
    depth = 0
    while i < len(ts):
        word = ts[i].text
        if depth or word == "[":
            depth += (word == "[") - (word == "]")
            i += 1
        elif word == ".":
            i = after(i + 1)
        else:
            break
    return after_type_args(ts, i)


def _worker_markers(src):
    """A resolved leading place can be the draft's optional Core marker."""
    ts = src.tokens
    sites = list(src.trace("worker_marker"))
    if src.skipped_calls:
        logical = {h.tokens[0].line for h in headers(src) if h.kind == "fn"}
        sites.extend((row[1].start, None) for line, row in src.skipped_calls
                     if row[0].text == "invoke" or row[0].text == "call" and line in logical)
    expanded = {line for line, (_, words) in src.trace("inactive_worker")
                if re.match(r"(?:invoke|call)\s+\S+?[\s(]+with(?:[?\s,)]|$)", " ".join(words))}
    separator = re.compile(r",[ \t]*")
    for target, empty in sites:
        i = operands_at(src, target)
        enclosed = i < len(ts) and ts[i].text == "("
        if empty is None and i < len(ts) and ts[i].line != ts[i - 1].line:
            continue
        i += enclosed
        hit = CUT_MARKER.match(src.text, ts[i].start) if i < len(ts) else None
        if empty is None:
            if not hit:
                continue
            line = ts[i].line
            if hit[1] != "with" and line not in expanded and not any(
                expand_name(hit[1], env)[1] == "with" for env in _bindings_at(src, line)
            ):
                continue
            j = src.index_at(hit.end())
            if j < len(ts) and ts[j].text == ",":
                j += 1
            if j < len(ts) and ts[j].text in {"=>", ":", ".", "["}:
                continue
            src.review(target, "select this invocation to distinguish the draft marker from a place named 'with'")
            continue
        if not hit or hit[1] != "with":
            src.review(target, "remove the generated worker marker or write () for an empty call")
        elif empty and not enclosed:
            start = ts[i - 1].end
            if src.text[start:hit.start()].strip(" \t"):
                start = hit.start()
            src.replace(start, hit.end(1), "()")
        else:
            src.replace(hit.start(), hit.end(), "")
            if i + 1 < len(ts) and ts[i + 1].text == ",":
                comma = ts[i + 1]
                src.replace(comma.start, separator.match(src.text, comma.start).end(), "")


def _writebacks(src):
    """Join staged operands in selected calls and literal invocations."""
    ts = src.tokens
    arrows = {i for i in range(2, len(ts)-2)
              if ts[i].text == "=>" and ts[i-1].text == ts[i+1].text == ","}
    if not arrows:
        return
    targets = {pos for pos, _ in src.trace("worker_alias")}
    targets.update(pos + len(op) for pos, op in src.trace("calls")
                   if isinstance(op, str) and op.startswith("call"))
    targets.update(target.start for head, target in pairwise(ts) if head.text == "invoke")
    starts = {operands_at(src, pos) for pos in targets}
    stack = []
    spaced = None
    for i, t in enumerate(ts):
        if i in starts and t.text != "(":
            spaced = t.line
        if t.text in ("(", "[", "{"):
            stack.append(i)
        elif t.text in (")", "]", "}"):
            if stack:
                stack.pop()
        elif i in arrows and (stack[-1] in starts if stack else spaced == t.line):
            for j in (i-1, i+1):
                comma = ts[j]
                src.replace(comma.start, comma.end, " " if stack and comma.end == ts[j+1].start else "")


def _tuple_inputs(src, offset):
    # Only a final bare range can bind the draft's named tuple. A spaced
    # statement needs parentheses when it becomes the RHS of an assignment.
    ts = src.tokens
    i = operands_at(src, offset)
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
    _writebacks(src)
    _applications(src)
    _frame_operands(src)
    _direct_markers(src)
    _worker_markers(src)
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
