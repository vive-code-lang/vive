"""Expose the places and syntax shared by checked draft fragment expansions."""
from collections import defaultdict
from dataclasses import dataclass, field
from itertools import chain, groupby
from pathlib import Path
import re

from . import templates


@dataclass
class Fragment:
    callers: set = field(default_factory=set)
    bound: set = field(default_factory=set)
    rebound: set = field(default_factory=set)
    slots: set = field(default_factory=set)
    syntax: set = field(default_factory=set)
    scratch: set = field(default_factory=set)
    written: set = field(default_factory=set)
    shared: set = field(default_factory=set)
    labels: dict = field(default_factory=dict)
    declared: dict = field(default_factory=dict)
    composed: dict = field(default_factory=dict)
    literal_reads: set = field(default_factory=set)
    default_names: set = field(default_factory=set)
    inputs: set = field(default_factory=set)
    conflicts: set = field(default_factory=set)

    def share(self, names):
        self.inputs.update(names - self.bound)
        self.syntax.update(names)

    def observe(self, slots, syntax, written, forwarded):
        self.conflicts.update(self.rebound & forwarded & slots)
        required = ((written | forwarded) & (slots | syntax)) - self.bound
        changed = bool(required - self.inputs or slots - self.slots or syntax - self.syntax)
        self.inputs.update(required)
        self.slots.update(slots)
        self.syntax.update(syntax)
        return changed


def parameter_range(row):
    first = next(i for i, t in enumerate(row) if t.text in ("fragment", "family")) + 2
    end = next((i for i in range(first, len(row)) if row[i].text == "local"), len(row))
    return first, end


def insert_inputs(src, row, first, values, front):
    parens = first < len(row) and row[first].text == "(" and row[first].start == row[first-1].end
    if parens:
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


def _expose(fragment, src, row, rows, gaps, scopes):
    for site, name in sorted(fragment.literal_reads):
        provider, tokens = rows[site]
        root = fragment.composed[name]
        for i, t in enumerate(tokens):
            if t.text == name and (i == 0 or tokens[i-1].text not in (".", "::")):
                provider.replace(t.start, t.end, "{" + root + "}" + name[len(root):])
    for name in sorted(fragment.conflicts):
        src.review(row[0].start, f"the draft selected the caller's place {name}. "
                   f"Rename the fragment input {name} and pass the caller's place separately.")
    first, end = parameter_range(row)
    family = row[first - 2].text == "family"
    if fragment.scratch:
        has_locals = end < len(row) and [t.text for t in row[end+1:]] != [".."]
        prefix = " " if has_locals else " local "
        src.replace(row[-1].end, row[-1].end, prefix + " ".join(sorted(fragment.scratch)), order=2)
    names = sorted(fragment.inputs)
    if not names:
        return
    for name in names:
        token = fragment.labels.get(name) or fragment.declared.get(name)
        if token:
            src.replace(token.start, token.end, "{" + name + "}")
    # Required inputs precede defaults. Keep the old positional bindings
    # intact by supplying a prefix in this case, or a same-name suffix.
    front = any(t.text == "=" for t in row[first:end])
    inputs = names if family else [("syntax " if n in fragment.syntax else "place ") + n for n in names]
    private, mixed = _private_owners(fragment, src, rows, scopes)
    if mixed:
        roles = dict(zip(names, inputs))
        for plan in templates.lexical_defaults(src, row[:end], first, roles, rows, private, mixed):
            _insert_around(*plan)
        return
    insert_inputs(src, row[:end], first, inputs, front)
    for site in fragment.callers:
        caller, args = rows[site]
        if not front and site in gaps:
            last = args[-2] if args[-1].text == ")" else args[-1]
            if last.column == gaps[site]:
                continue
        first = templates.argument_start(args)
        insert_inputs(caller, args, first, names if family or front or site in gaps else [".."], front)


def _private_owners(fragment, src, rows, scopes):
    provider = src.bindings["syntax"]
    lexical = fragment.inputs & fragment.syntax & provider.keys()
    if not lexical or len(fragment.callers) < 2:
        return {}, set()
    private = {}
    for site in fragment.callers:
        caller = rows[site][0]
        same = {k for k in lexical if caller.bindings["syntax"].get(k) == provider[k]}
        if parent := scopes.get(site):
            same -= parent.bound | parent.inputs
        private[site] = same
    return private, set.union(*private.values()) - set.intersection(*private.values())


def _insert_around(src, row, first, fields):
    parens = first < len(row) and row[first].text == "(" and row[first].start == row[first-1].end
    sep = ", " if parens else " "
    pending = []
    for arg in fields:
        if isinstance(arg, str):
            pending.append(arg)
        elif pending:
            src.replace(arg.start, arg.start, sep.join(pending) + sep, order=-2)
            pending.clear()
    if pending:
        insert_inputs(src, row, first, pending, False)


def operands(op):
    # A frame window contains its base, offset and count.
    arguments = set(op["words"][1:]) - set(op["targets"])
    return {n for arg in arguments for n in re.split(r"[\[\],]", arg)}


def worker_sites(files):
    for src in files.values():
        for pos, (target, (name, formals)) in src.trace("worker"):
            yield (target, f"{src.path}:{src.position(pos)[0]}"), name, formals


def _write_site(src, slot):
    file, (row, col) = slot["site"]
    path, line, _ = src.authored(file, row, col)
    return f"{path}:{line}"


def _targets(ws):
    if ws[0] == "jump":
        return ws[1:]
    for marker in ("->", "else"):
        if marker in ws:
            return ws[ws.index(marker)+1:]
    return ()


def _owners(files, owner, words, rows):
    locals_, labels, assignments = defaultdict(dict), defaultdict(dict), defaultdict(dict)
    for src in files.values():
        selected = {(line, name): choice for (line, _), (name, choice) in src.trace("row_names")}

        def binding(pos, name, alias=False):
            line = src.position(pos)[0]
            site = f"{src.path}:{line}"
            home = owner.get(site)
            if not home:
                return
            choice = selected.get((line, name))
            if choice:
                root, source = choice
                if source != "]":
                    # A table or a literal reference to a name in a supplied row.
                    key = source or root
                    if key in home.written and key not in home.bound:
                        home.share({key})
                elif root in home.written and root.isidentifier():
                    home.scratch.add(root)
                    if name != root:
                        home.composed[name] = root
                    if alias:
                        # A place alias can escape without its own physical slot.
                        home.shared.add(root)
            elif name not in words[site]:
                row = rows[site][1]
                for root, hole in zip(row, row[1:]):
                    if (root.text in home.declared and name.startswith(root.text)
                            and hole.text == "{" and root.end == hole.start):
                        home.composed[name] = root.text
                        break
                else:
                    # A nested expansion can choose a binding through an input.
                    home.syntax.add(name)

        for pos, (name, opened) in src.trace("frame_alias"):
            site = f"{src.path}:{src.position(pos)[0]}"
            home = owner.get(site)
            if not home or rows[site][1][0].text != "place":
                continue
            if name.isidentifier() and (opened or name in words[site]):
                home.share({name})
            binding(pos, name, True)
        for pos, name in src.trace("frame_scratch"):
            site = f"{src.path}:{src.position(pos)[0]}"
            if (home := owner.get(site)) and name in home.written and name not in home.bound:
                home.scratch.add(name)
        for pos, (_, (name, _)) in src.trace("worker"):
            binding(pos, name)
        for event, index in (("frame_local", locals_), ("frame_label", labels)):
            for pos, (path, (proc, name)) in src.trace(event):
                key = src.locate(path), proc.partition("<")[0]
                site = f"{src.path}:{src.position(pos)[0]}"
                index[key][name] = owner.get(site)
                if event == "frame_local":
                    binding(pos, name)
        for pos, slot in src.trace("assignments"):
            site = _write_site(src, slot)
            if not slot["lexical"] and "=" not in words.get(site, ()):
                header = f"{src.path}:{src.position(pos)[0]}"
                assignments[header][slot["name"]] = owner.get(site)
        for pos, name in src.trace("frame_handler"):
            site = f"{src.path}:{src.position(pos)[0]}"
            if (f := owner.get(site)) and name in words[site] and name not in f.labels:
                f.share({name})
    return locals_, labels, assignments


def _frame(proc, facts):
    # Core can locate all slots at the frame's first command. The
    # declaration and first-write events preserve each slot's source.
    locals_, labels, assignments = facts
    key = proc["origin"], proc["sourceName"]
    introduced = assignments[proc["location"]] | locals_[key]
    slots = {s["name"]: introduced.get(s["name"]) for s in proc["locals"]}
    return {s["name"]: None for s in proc["args"]} | slots, labels[key]


def _observe_slots(op, fragment, written, slots, labels):
    outer = set()
    for name in operands(op) & slots.keys():
        home = slots[name]
        if home is not fragment:
            outer.add(name)
            if home:
                home.shared.add(home.composed.get(name, name))
        elif home and name in written and name not in home.bound:
            if name in home.composed:
                home.literal_reads.add((op["location"], name))
            else:
                home.scratch.add(name)
    for name in _targets(op["words"]):
        target = labels.get(name)
        if fragment is target:
            continue
        if fragment and name in written:
            fragment.share({name})
        if target and name in target.labels:
            target.share({name})
    return outer


def _locals(files, fragments, owner):
    for f in fragments:
        # Keep a destination visible when one caller supplies or reads
        # it. A loan, for instance, may be introduced by buffer.borrow.
        shared = (f.scratch & (f.slots | f.shared)) | (f.declared.keys() & f.shared)
        f.bound.difference_update(shared)
        f.share(shared)
        f.scratch.difference_update(f.inputs)
        f.bound.update(f.scratch)
    # Physical writes introduce private scratch without a declaration in
    # the caller. Let the assignment rule allocate the remaining slots.
    for src in files.values():
        slots = src.trace("assignments")
        slots[:] = [(pos, slot) for pos, slot in slots
                    if not ((f := owner.get(_write_site(src, slot))) and slot["name"] in f.scratch)]


def _selectors(src, owner):
    # A declaration selector runs before the file has expanded rows.
    # Its authored site sees the collections supplied by each instantiation.
    for (line, column), name in src.trace("selector_reads"):
        if template := owner.get(f"{src.path}:{line}"):
            for call in template.callers:
                yield src.offset(line, column), (call.rsplit(":", 1)[0], name)


def syntax_scope(src):
    return src.bindings["syntax"] | {r["alias"]: r["path"] for r in src.imports if r["alias"]}


def syntax_names(value):
    return {t.partition(".")[0] for t in re.findall(r"[A-Za-z_][\w.]*", value)}


def _syntax_reads(files, owner, words):
    bindings = {src: syntax_scope(src) for src in files.values()}
    for src in files.values():
        for line, name in src.fragment_inputs:
            site = f"{src.path}:{line}"
            template = owner.get(site)
            if template and name in words[site] | template.default_names:
                template.share({name})
        qualified = {pos for key in ("bare_members", "member_prefixes") for pos, _ in src.trace(key)}
        for pos, (path, value) in chain(src.trace("syntax_read"), _selectors(src, owner)):
            site = f"{src.path}:{src.position(pos)[0]}"
            fragment = owner.get(site)
            caller = files.get(Path(src.locate(path)))
            if not fragment or not caller or caller is src:
                continue
            names = syntax_names(value)
            # The qualifier may have been inserted before a short code member.
            # A substituted default can also read its caller's selected family.
            if pos not in qualified:
                names.intersection_update(words[site] | fragment.default_names)
            selected = {n for n in names if n in bindings[caller] and
                        bindings[caller][n] != bindings[src].get(n)}
            # A local annotation was collected with the places before :=.
            fragment.bound.difference_update(selected & fragment.declared.keys())
            fragment.share(selected)


def rewrite(files, sdk=()):
    fragments = defaultdict(Fragment)
    for src in files.values():
        uses = chain(src.trace("fragment_use"), src.trace("family_use"))
        for call, (provider, (line, bindings)) in uses:
            path = Path(src.locate(provider))
            if path not in files:
                continue
            f = fragments[f"{path}:{line}"]
            f.callers.add(f"{src.path}:{call}")
            for name, value in bindings:
                f.bound.add(name)
                if value != name:
                    f.rebound.add(name)
    if not fragments:
        return

    rows, owner, families, words, gaps = {}, {}, {}, {}, {}
    forwarded = defaultdict(set)
    for src in files.values():
        active = None
        for line, ts in groupby(src.tokens, key=lambda t: t.line):
            row = list(ts)
            site = f"{src.path}:{line}"
            rows[site] = src, row
            if active and row[0].column > margin:
                src.template_lines[line] = header
                labels = [t.text for t in row]
                words[site] = set(labels)
                if family:
                    families[site] = active
                    continue
                owner[site] = active
                active.written.update(labels)
                editor = labels[0] == "edit" and "->" in labels
                if len(labels) == 2 and labels[1] == ":":
                    active.labels[labels[0]] = row[0]
                elif ":=" in labels or labels[0] == "let" or editor:
                    start = labels.index("->") + 1 if editor else 0
                    stops = ("?", "else") if editor else ("=", ":=")
                    end = next((i for i in range(start, len(row)) if labels[i] in stops), len(row))
                    for i, token in enumerate(row[start:end], start):
                        name = token.text
                        if name not in active.bound:
                            typed = i+1 < end and row[i+1].text == ":"
                            active.declared[name] = token if typed else None
                            active.bound.add(name)
            elif site in fragments and any(t.text in ("fragment", "family") for t in row[:2]):
                active, margin = fragments[site], row[0].column
                header = line
                family = any(t.text == "family" for t in row[:2])
                begin = next((i+1 for i, t in enumerate(row) if t.text == "="), len(row))
                active.default_names = {t.text for t in row[begin:]}
                for value in src.qualified_defaults.get(line, {}).values():
                    active.default_names.update(re.findall(r"\w+", value))
            else:
                active = None
        for line, col, _, required, optional in src.trace("template_ranges"):
            site = f"{src.path}:{line}"
            gaps[site] = col
            if site in owner:
                words[site].update(required + optional)
        for pos, names in src.trace("fragment_roles"):
            forwarded[f"{src.path}:{src.position(pos)[0]}"].update(names)
        for pos, (kind, fields) in src.trace("forwarding"):
            site = f"{src.path}:{src.position(pos)[0]}"
            for name, override in fields:
                if kind in ("scope", "frame") and override != "":
                    forwarded[site].add(name)
                elif kind == "mixed" and override and override.split()[-1].lstrip("&") == name:
                    forwarded[site].add(name)

    facts = _owners(files, owner, words, rows)
    declarations = {key: (name, owner.get(key[1]), formals)
                    for key, name, formals in worker_sites(files)}
    origins = {src: dict(src.bindings["origins"]) for src in files.values()}
    for src in files.values():
        # A caller can compile a local worker written in an imported fragment.
        workers = {p["name"]: binding for p in src.procedures
                   if (binding := declarations.get((p["sourceName"], p["location"])))}
        for proc in src.procedures:
            _, home, formals = workers.get(proc["name"], (None, None, ()))
            slots, labels = _frame(proc, facts)
            for op in proc["body"]:
                site = op["location"]
                fragment = owner.get(site)
                outer = _observe_slots(op, fragment, words.get(site, ()), slots, labels)
                called = set()
                for target in op["targets"]:
                    if target in workers:
                        name, declaring, _ = workers[target]
                        if declaring is not fragment:
                            called.add(name)
                            if declaring:
                                declaring.shared.add(declaring.composed.get(name, name))
                if fragment:
                    if fragment is home:
                        outer.difference_update(formals)
                    provider = rows[site][0]
                    if provider is not src:
                        called.update(name for name in op["targets"]
                                      if name in origins[src] and origins[src][name] != origins[provider].get(name))
                    fragment.observe(outer, called, words[site], forwarded[site])

    scopes = owner | families
    _syntax_reads(files, scopes, words)
    for src in files.values():
        for pos, (_, (path, name, declaration)) in src.trace("signature_read"):
            line, _ = src.position(pos)
            site = f"{src.path}:{line}"
            template = scopes.get(site)
            if not template or name not in words[site]:
                continue
            # Local contracts retain their declaration site. Imported groups
            # come from the file in which the draft expanded the template.
            scope, start = (src.authored(path, *declaration)[:2] if declaration
                            else (Path(src.locate(path)), 0))
            if scope != src.path or start > line:
                template.share({name})
    _locals(files, fragments.values(), owner)
    # A nested call also needs any caller bindings forwarded implicitly.
    pending = [*fragments.values(), *sdk]
    while pending:
        inner = pending.pop()
        for site in inner.callers:
            if (family := families.get(site)) and family.observe(set(), inner.syntax, words[site], inner.inputs):
                pending.append(family)
            if (outer := owner.get(site)) and outer.observe(
                    inner.slots, inner.syntax, words[site], forwarded[site] | inner.inputs):
                pending.append(outer)
    for _, home, formals in declarations.values():
        if home:
            home.syntax.update(home.inputs.intersection(formals))
    # Static substitution can bind a name supplied in an expression.
    # An ordinary use of that same name still needs the caller's place.
    for src in files.values():
        for line, name in src.trace("fragment_binder"):
            site = f"{src.path}:{line}"
            f = owner.get(site)
            if f and name in words[site] and name not in f.bound:
                if name in f.inputs:
                    f.syntax.add(name)
                else:
                    f.scratch.add(name)
    for site, fragment in fragments.items():
        if fragment.inputs or fragment.conflicts or fragment.scratch or fragment.literal_reads:
            _expose(fragment, *rows[site], rows, gaps, scopes)
