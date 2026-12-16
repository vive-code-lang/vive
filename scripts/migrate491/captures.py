"""Expose the places and syntax shared by checked draft fragment expansions."""
from bisect import bisect_left
from collections import defaultdict
from dataclasses import dataclass, field
from functools import cache
from itertools import chain, pairwise
from pathlib import Path
import re

from . import assignments, columns, forwarding, substitutions, templates
from .edits import all_spellings, fresh, indent
from .fields import bind_fields, lexical_rows
from .names import fresh_alias, private_workers, quote_place, receiver_roles, storage_parts
from .products import TYPED, type_rows
from .templates import NAME, expand_name, parameter_tokens
from .template_inputs import insert_inputs, parameter_range, shared_expansions, trailing_blocks


@dataclass(eq=False)
class Fragment:
    callers: set = field(default_factory=set)
    bound: set = field(default_factory=set)
    rebound: set = field(default_factory=set)
    binder_prefixes: set = field(default_factory=set)
    column_names: dict = field(default_factory=dict)
    supplied_columns: set = field(default_factory=set)
    supplied_names: dict = field(default_factory=dict)
    default_sources: dict = field(default_factory=dict)
    instances: list = field(default_factory=list)
    parameters: set = field(default_factory=set)
    slots: set = field(default_factory=set)
    syntax: set = field(default_factory=set)
    scratch: set = field(default_factory=set)
    written: set = field(default_factory=set)
    indices: set = field(default_factory=set)
    shared: set = field(default_factory=set)
    labels: dict = field(default_factory=dict)
    declared: dict = field(default_factory=dict)
    composed: dict = field(default_factory=dict)
    literal_reads: set = field(default_factory=set)
    default_names: set = field(default_factory=set)
    selection_uses: dict = field(default_factory=dict)
    caller_columns: dict = field(default_factory=dict)
    worker_rows: list = field(default_factory=list)
    inputs: set = field(default_factory=set)
    code_selectors: set = field(default_factory=set)
    fallbacks: dict = field(default_factory=dict)
    conflicts: set = field(default_factory=set)

    def keyword(self, word, *values):
        if not self.instances:
            return word in values
        return all(expand_name(word, args)[1] in values for _, _, args, _ in self.instances)

    def share(self, names):
        self.inputs.update(names - self.bound)
        self.syntax.update(names)

    def share_local(self, name):
        self.shared.add(self.composed.get(name, name))

    def default_origin(self, key, omitted):
        # Follow earlier inputs to a caller's argument or a literal in this header.
        token = None
        while key in omitted and key in self.default_sources:
            key, token = self.default_sources[key]
        return key, token

    def member(self, role, value, overrides):
        self.share({role})
        self.fallbacks.setdefault(role, (value, {}))[1].update(overrides)
        return role

    def column_name(self, src, key):
        if key not in self.column_names:
            alias = fresh(self.inputs | src.spellings, "column_" + key)
            self.column_names[key] = self.member(alias, key, {})
        return self.column_names[key]

    def bind_column(self, src, t, column):
        if t.text in self.binder_prefixes:
            src.replace(t.start, t.end, "{" + self.column_name(src, t.text) + "}")
        if column in self.written and "{" + column + "}" not in self.bound:
            self.share({column})

    def observe(self, slots, syntax, written, forwarded):
        self.conflicts.update(self.rebound & forwarded & slots)
        required = ((written | forwarded) & (slots | syntax)) - self.bound
        required.update(self.conflicts)
        changed = bool(required - self.inputs or slots - self.slots or syntax - self.syntax)
        self.inputs.update(required)
        self.slots.update(slots)
        self.syntax.update(syntax)
        return changed


def _expose(fragment, src, row, rows, gaps, scopes):
    for site, name in sorted(fragment.literal_reads):
        provider, tokens = rows[site]
        root = fragment.composed[name]
        for i, t in enumerate(tokens):
            if t.text == name and (i == 0 or tokens[i-1].text not in (".", "::")):
                provider.replace(t.start, t.end, "{" + root + "}" + name[len(root):])
    first, end = parameter_range(src, row)
    syntax_only = any(t.text in ("family", "asm") for t in row[:first - 1])
    if fragment.scratch:
        has_locals = end < len(row) and [t.text for t in row[end+1:]] != [".."]
        prefix = " " if has_locals else " local "
        src.replace(row[-1].end, row[-1].end, prefix + " ".join(sorted(fragment.scratch)), order=2)
    names = sorted(fragment.inputs)
    src.exposed_inputs.update((row[0].line, n) for n in fragment.inputs & fragment.syntax)
    if not names and not fragment.selection_uses and not fragment.fallbacks:
        return
    for name in names:
        token = fragment.labels.get(name) or fragment.declared.get(name)
        if token and (token.start, token.end) not in src.bound_names:
            src.replace(token.start, token.end, "{" + name + "}")
    # Required inputs precede defaults. Keep the old positional bindings
    # intact by supplying a prefix in this case, or a same-name suffix.
    front = any(t.text == "=" for t in row[first:end])
    if syntax_only:
        inputs = [fragment.supplied_names.get(n, n) for n in names]
        arguments = names
    else:
        arguments = [quote_place(n) for n in names]
        inputs = [("syntax " if n in fragment.syntax else "place ") + arg
                  for n, arg in zip(names, arguments)]
    private, mixed = _private_owners(fragment, src, rows, scopes)
    shared = src.shared_templates.get(row[0].line)
    if shared and not any(mixed & omitted for omitted in private.values()):
        def supplied(site):
            call = f"{site[0]}:{site[1]}"
            return [fragment.fallbacks[key][1].get(call, arg) if key in fragment.fallbacks else arg
                    for key, arg in zip(names, arguments)]
        shared.supply(inputs, supplied)
        return
    if mixed:
        src.added_defaults.add(row[0].line)
        roles = dict(zip(names, inputs))
        for plan in templates.lexical_defaults(src, row[:end], first, roles, rows, private, mixed, fragment.fallbacks):
            _insert_around(*plan)
        return
    insert_inputs(src, row[:end], first, inputs, front)
    for site in fragment.callers:
        caller, args = rows[site]
        if not front and not fragment.supplied_names and site in gaps:
            last = args[-2] if args[-1].text == ")" else args[-1]
            # Explicit braced arguments can follow a draft's final
            # marker. Append the new inputs after those operands.
            column, trailing = gaps[site]
            if last.column == column and not trailing:
                continue
        first = templates.argument_start(args)
        insert_inputs(caller, args, first, arguments if syntax_only or front or site in gaps else [".."], front)


def _private_owners(fragment, src, rows, scopes):
    provider = src.bindings["syntax"]
    lexical = fragment.inputs & fragment.syntax & provider.keys()
    members = fragment.fallbacks
    if not members and not fragment.selection_uses and (not lexical or len(fragment.callers) < 2):
        return {}, set()
    # A selected bare name can also denote a caller's place on other rows.
    # When all uses pass it by name, expose one required input on every call.
    for name in fragment.slots & members.keys() & (fragment.supplied_columns | fragment.caller_columns.keys()):
        fallback, given = members[name]
        if name == fallback and name not in provider and set(given.values()) <= {name}:
            del members[name]
    lexical -= members.keys()
    private = {}
    for site in fragment.callers:
        caller = rows[site][0]
        same = {k for k in lexical if caller.bindings["syntax"].get(k) == provider[k]}
        if parent := scopes.get(site):
            same -= parent.bound | parent.inputs
        same.update(k for k, (_, given) in members.items() if site not in given)
        # A checked selection takes precedence over a relay's fallback.
        for key, uses in fragment.selection_uses.items():
            if site in uses:
                same.discard(key)
            elif key not in lexical or key not in caller.bindings["syntax"]:
                same.add(key)
        private[site] = same
    mixed = set.union(*private.values()) - set.intersection(*private.values())
    return private, mixed | members.keys() | (fragment.selection_uses.keys() & fragment.bound)


def _insert_around(src, row, first, fields):
    sep = ", " if templates.parenthesized(row, first) else " "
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


def _selected_contracts(src):
    return {(at, name) for at, (_, (_, name, _, _)) in src.trace("signature_read")}


def _shared_worker_labels(files, owner, borrowed, replaced):
    """Make worker binders visible where the draft captured a supplied name."""
    @cache
    def brace(start, end):
        # Repeated instantiations share one edit of the written label.
        return lambda read: "{" + read(start, end).strip("{}") + "}"

    for src in files.values():
        selected = _selected_contracts(src)
        plain = ((at, head, name, name, name)
                 for at, (head, (_, name)) in src.trace("worker_label"))
        opened = ((at, head, name, slot, field)
                  for at, (head, (name, (slot, field))) in src.trace("worker_open"))
        for at, head, name, slot, field in chain(plain, opened):
            home = owner.get(f"{src.path}:{src.position(at)[0]}")
            calls = src.invocations.get(tuple(head))
            if not home or not calls:
                continue
            if slot in borrowed[home]:
                if any(field in row for row, *_ in home.worker_rows):
                    home.share({field})
                # The selected signature gives a supplied field its worker scope.
                if field in home.syntax and (at, name) in selected:
                    home.share({name})
            inputs = replaced[home, slot]
            if slot not in borrowed[home] and not any(
                    key in inputs and field in syntax_names(value) for key, value in calls[0][1]):
                continue
            token = NAME.match(src.text, at)
            if not token:
                continue
            role, expanded = expand_name(token[0], dict(calls[0][1]))
            route = [f"{path}:{line}" for (path, line), _ in calls]
            # A forwarded place keeps this name after the formal is renamed.
            if at in src.caller_labels and role in home.conflicts:
                continue
            choices, _ = src.member_inputs
            literal = choices.get(at) == {False}
            if role in home.bound and (not literal or expanded == role):
                # A numeric row can leave a caller-supplied label unchanged.
                if literal and token[0] == role:
                    choices[at] = {True}
                yield home, role, route
            elif expanded == name or token[0].strip("{}") == name:
                # The first part lends its scope to the whole binder.
                prefix = token[0].partition("{")[0] or token[0]
                role = prefix.strip("{}")
                # A literal binder may share a spelling with an unrelated
                # default in this template or a forwarding template.
                end = at + len(prefix)
                src.replace(at, end, brace(at, end), order=-1)
                scope = home
                for depth, site in enumerate(route):
                    if role in scope.bound:
                        if depth and role not in scope.conflicts and dict(calls[depth][1]).get(role) == role:
                            yield scope, role, route[depth:]
                            break
                        scope.conflicts.add(role)
                        scope.inputs.add(role)
                    scope.share({role})
                    scope = owner.get(site)
                    if not scope:
                        break


def worker_sites(files):
    for src in files.values():
        for pos, worker in src.trace("worker"):
            yield (worker.target, f"{src.path}:{src.position(pos)[0]}"), worker.name, worker.formals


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


def _share_place_prefix(src, fragment, pos, expanded, name, parents=()):
    """Forward the checked first parts of a place selected by an expansion."""
    parts = src.place_prefixes.get((pos, expanded, name))
    if not parts and (calls := src.enclosing(expanded, pos)):
        args = dict(calls[0][1])
        key, _ = _name_input(src, pos, args)
        if key in args:
            parts = {args[key]}
    if parts:
        for home in chain((fragment,), parents):
            home.syntax.update(parts)
            home.share(parts & (home.written | home.default_names))


def _owners(files, owner, words, rows, fragments):
    locals_, labels, assignments, scoped = (defaultdict(dict) for _ in range(4))
    actuals = {f"{src.path}:{line}": dict(terms) for src in files.values()
               for line, terms in src.trace("template_actuals")}

    def supplied_label(src, pos, head, name, fragment):
        """Follow the part that supplies a label's scope back to its argument."""
        word = token[0] if (token := NAME.match(src.text, pos)) else ""
        for (file, line), args in src.invocations.get(head, ()):
            site = f"{file}:{line}"
            if not fragment or site not in fragment.callers:
                break
            env = dict(args)
            role, selected = expand_name(word, env)
            if role not in env:
                prefix, marker, _ = word.partition("{")
                if prefix and marker:
                    return fragment, prefix
                break
            if selected != env[role]:
                name = env[role]
            terms = actuals[site]
            omitted = {key for key, (col, _) in terms.items() if col is None}
            key, token = fragment.default_origin(role, omitted)
            src = files[Path(file)]
            if key:
                col, _ = terms[key]
                term = NAME.match(src.text, src.offset(line, col)) if col else None
                word = term[0] if term else key
            else:
                if token.text != name:
                    break
                fragment.member(role, name, {site: name})
                word = name
            fragment = owner.get(site)
            if not fragment or name in fragment.bound:
                continue
            row = any(start.line < line <= stop.line and word in names
                      for start, stop, names in src.static_scopes.values())
            if word == name or row:
                if row and word == name:
                    fragment.share({name})
                else:
                    fragment.scratch.add(name)
                return fragment, name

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

        local_aliases = set()
        for pos, (name, opened, path) in src.trace("frame_alias"):
            line = src.position(pos)[0]
            site = f"{src.path}:{line}"
            home = owner.get(site)
            if not home:
                continue
            local_aliases.add((src.template_lines[line], name, path))
            head = NAME.match(src.text, rows[site][1][0].start)
            if not head or not home.keyword(head[0], "place"):
                continue
            if name.isidentifier() and (opened or name in words[site]):
                home.share({name})
            binding(pos, name, True)
        # Workers carry the underlying slot. A captured field needs its
        # written name. A projection introduced by a local loop stays local.
        for pos, (expanded, (name, path)) in src.trace("alias_read"):
            line = src.position(pos)[0]
            site = f"{src.path}:{line}"
            home = owner.get(site) or fragments.get(site)
            if not home or (src.template_lines.get(line), name, path) in local_aliases:
                continue
            # A literal, including one in a forwarded argument or a
            # default, supplies the scope of the whole composed name.
            part = src.tokens[src.index_at(pos)].text
            if part == "{":
                _share_place_prefix(src, home, pos, expanded, name)
            elif part.isidentifier() and part in words.get(site, home.default_names):
                home.share({part})
        for pos, (path, (proc, (slot, name))) in src.trace("scoped_place"):
            key = src.locate(path), proc.partition("<")[0]
            site = f"{src.path}:{src.position(pos)[0]}"
            scoped[key][slot] = owner.get(site), name
            binding(pos, name)
            if (home := owner.get(site)) and name not in home.bound:
                # A supplied block may be the only user of a field opened by '..'.
                if name in home.written or {"with", ".."} <= words[site]:
                    home.scratch.add(name)
        for pos, worker in src.trace("worker"):
            binding(pos, worker.name)
        for pos, (path, (proc, name)) in src.trace("frame_local"):
            key = src.locate(path), proc.partition("<")[0]
            locals_[key][name] = owner.get(f"{src.path}:{src.position(pos)[0]}")
            binding(pos, name)
        for pos, (head, (path, (proc, name))) in src.trace("frame_label"):
            key = src.locate(path), proc.partition("<")[0]
            home = owner.get(f"{src.path}:{src.position(pos)[0]}")
            parent, root = supplied_label(src, pos, head, name, home) or (home, name)
            labels[key][name] = home, parent, root
        for pos, slot in src.trace("assignments"):
            site = _write_site(src, slot)
            frame = slot.get("external_frame")
            if frame or not slot["lexical"] and "=" not in words.get(site, ()):
                header = frame or f"{src.path}:{src.position(pos)[0]}"
                home = owner.get(site)
                assignments[header][slot["name"]] = home
                if home and slot["name"] not in words[site]:
                    home.syntax.add(slot["name"])
        for pos, name in src.trace("frame_handler"):
            site = f"{src.path}:{src.position(pos)[0]}"
            if (f := owner.get(site)) and name in words[site] and name not in f.labels:
                f.share({name})
    return locals_, labels, assignments, scoped


def _frame(proc, facts):
    # Core can locate all slots at the frame's first command. The
    # declaration and first-write events preserve each slot's source.
    locals_, labels, assignments, scoped = facts
    key = proc["origin"], proc["sourceName"]
    header = proc["location"]
    introduced = assignments.get((proc["origin"], header), assignments[header]) | locals_[key]
    slots = {s["name"]: (None, s["name"]) for s in proc["args"]}
    # An opened field or branch local has a fresh physical slot. Keep
    # its owner and source name together for every use of the frame.
    for slot in proc["locals"]:
        name = slot["name"]
        slots[name] = scoped[key].get(name, (introduced.get(name), name))
    return slots, labels[key]


def _observe_slots(op, used, fragment, written, slots, labels):
    outer = set()
    if fragment:
        used = used | {arg.partition(".")[0] for arg in used}
    forwarded = ".." in written and op["targets"]
    for slot in used & slots.keys():
        home, name = slots[slot]
        if home is not fragment:
            outer.add(name)
            if home:
                home.share_local(name)
        elif home and name not in home.bound and (name in written or forwarded):
            if name in home.composed:
                home.literal_reads.add((op["location"], name))
            else:
                home.scratch.add(name)
    for name in _targets(op["words"]):
        target, supplier, root = labels.get(name, (None, None, name))
        if fragment is target or (fragment is supplier and root == name):
            continue
        if fragment and name in written:
            fragment.share({name})
        if supplier and (supplier is not target or root != name or name in supplier.labels):
            supplier.share({root})
    return outer


def _locals(files, fragments, owner, rows):
    for f in fragments.values():
        # Keep a destination visible when one caller supplies or reads
        # it. A loan, for instance, may be introduced by buffer.borrow.
        shared = (f.scratch & (f.slots | f.shared)) | (f.declared.keys() & f.shared)
        f.bound.difference_update(shared)
        f.share(shared)
        f.scratch.difference_update(f.inputs)
        f.bound.update(f.scratch)
    # A private output read across branches needs a declaration in the
    # fragment containing the first write.
    private = defaultdict(list)
    for src in files.values():
        slots = src.trace("assignments")
        retained = []
        for pos, slot in slots:
            f = owner.get(_write_site(src, slot))
            if not f or slot["name"] not in f.scratch:
                retained.append((pos, slot))
            elif slot["shared"] or "external_frame" in slot:
                private[f].append(slot)
        slots[:] = retained
    for site, f in fragments.items():
        if f in private:
            src, header = rows[site]
            f.scratch.difference_update(slot["name"] for slot in private[f])
            src._traces.setdefault("assignments", []).extend((header[0].start, slot) for slot in private[f])


def _place_uses(src, owner):
    for pos, (expanded, names) in src.trace("expanded_roles"):
        if fragment := owner.get(f"{src.path}:{src.position(pos)[0]}"):
            yield fragment, pos, expanded, names
    operands = ((pos, (site, name)) for pos, (site, (name, _)) in src.trace("type_place"))
    for pos, (expanded, name) in chain(src.trace("member_shadows"), src.trace("place_write"), operands):
        if fragment := owner.get(f"{src.path}:{src.position(pos)[0]}"):
            if name in fragment.inputs or (name in fragment.written and name in fragment.slots):
                yield fragment, pos, expanded, (name,)


def _selected_places(files, owner):
    """Bind common places at entry and names used by selected arms at the use."""
    selected_roles = defaultdict(lambda: defaultdict(set))
    for src in files.values():
        for fragment, pos, expanded, names in _place_uses(src, owner):
            # An identical relay call can select different caller-local workers.
            path = tuple((f"{file}:{line}", tuple(sorted(dict(args).items())))
                         for (file, line), args in src.enclosing(expanded, pos))
            for i, (caller, _) in enumerate(path):
                if caller in fragment.callers:
                    selected_roles[fragment][path[i:]].update(names)
                    break

    # An expansion can skip every place use under a static arm.
    # Its empty set makes those places optional at the fragment boundary.
    for fragment, paths in selected_roles.items():
        roles = set.union(*paths.values()) - fragment.bound - fragment.scratch - fragment.syntax
        observed = {path[0] for path in paths}
        instances = ((site, tuple(sorted(args.items()))) for site, _, args, _ in fragment.instances)
        common = set.intersection(*paths.values()) if observed.issuperset(instances) else set()
        fragment.inputs.update(roles)
        fragment.syntax.update(roles - common)


def _expanded_uses(caller, index, template):
    path = str(caller.path)
    sites = tuple(f"{source}:{at}" for (source, at), _ in caller.invocations.get((path, index), ()))
    for i, site in enumerate(sites):
        if site in template.callers:
            yield sites[i:], caller.origins[path][index - 1][4]


def _selection_callers(template, owner):
    """Find the files supplying catalogs through nested fragment expansions."""
    pending, seen = [template], set()
    while pending:
        for site, caller, _, _ in pending.pop().instances:
            if site not in seen:
                seen.add(site)
                yield caller
                if parent := owner.get(site):
                    pending.append(parent)


def _syntax_sites(src, owner, files):
    for read in chain(src.trace("syntax_read"), src.type_cells):
        pos, ((path, index), value) = read
        # Type spelling uses the whole application. Names belong to their
        # individual argument sites, including an interpolated loop field.
        if value.startswith("<"):
            continue
        site = f"{src.path}:{src.position(pos)[0]}"
        if site in owner and (caller := files.get(src.path_for(path))):
            typed = read in src.type_reads or read in src.type_cells
            yield site, pos, caller, value, _expanded_uses(caller, index, owner[site]), typed
    # Static controls have no output row. Keep the actual enclosing bindings
    # even when a guard skips its entire body.
    reads = defaultdict(dict)
    for (line, column), name in src.trace("selector_reads"):
        if f"{src.path}:{line}" in owner:
            reads[line][src.offset(line, column), name] = None
    active = set()
    for path, (line, (at, bindings)) in src.trace("selector_use"):
        site = f"{src.path}:{line}"
        if site not in owner or not (caller := files.get(src.path_for(path))):
            continue
        active.add(line)
        env = dict(bindings)
        use = f"{caller.path}:{at}", line
        if src.selector_scopes.setdefault(use, env) != env:
            src.selector_scopes[use] = None
        for pos, name in reads[line]:
            key, value = _name_input(src, pos, env)
            if key == name and value.isidentifier():
                name = value
            yield site, pos, caller, name, [((f"{caller.path}:{at}",), env)], False
    for line in sorted(reads.keys() - active):
        site = f"{src.path}:{line}"
        for caller in _selection_callers(owner[site], owner):
            for pos, name in reads[line]:
                yield site, pos, caller, name, (), False


def syntax_scope(src):
    syntax = src.bindings["syntax"]
    # A named table can register only its flat workers in the draft.
    tables = {owner: [ref[0], owner] for scope in src.column_scopes for worker, (owner, _) in scope
              if owner not in syntax and isinstance(ref := syntax.get(worker), list)}
    return tables | syntax | {r["alias"]: r["path"] for r in src.imports if r["alias"]}


def syntax_names(value):
    return {t.partition(".")[0] for t in re.findall(r"[A-Za-z_][\w.]*", value)}


_CATALOG = re.compile(NAME.pattern + r"(?=\s*:\s*:)")


def _member_sites(src, sites, families, capture, catalogs):
    """A single name prefix can select both caller codes and a private variant."""
    if not src.selectors:
        yield from sites
        return
    patterns = defaultdict(list)
    forms = {s["selector"]: s for s in src.selectors}
    for read in sites:
        site, pos, caller, name, selected, uses, typed = read
        if site in families and name.isidentifier() and (term := _CATALOG.match(src.text, pos)):
            index = src.index_at(pos)
            loop = next((k for k, s in reversed(forms.items()) if s["first"] <= index < s["stop"]), None)
            if loop is not None:
                patterns[loop, term[0]].append((site, pos, caller, name, selected, list(uses), typed))
                continue
        yield read

    for (loop, pattern), reads in sorted(patterns.items()):
        inherited, overrides = set(), defaultdict(set)
        cells = []
        for _, _, _, name, selected, uses, _ in reads:
            for route, env in uses:
                (overrides[name] if name in selected else inherited).add(route)
                cells.append((name, env))
        if not any(inherited & routes for routes in overrides.values()):
            yield from reads
            continue
        family = families[reads[0][0]]
        names = {n: n for n, _ in cells}
        for name, routes in overrides.items():
            names[name] = capture(src, family, name, routes, "owner_")
        role = catalogs.select(src, forms[loop], pattern, names, cells)
        for pos in {pos for _, pos, *_ in reads}:
            src.replace(pos, pos + len(pattern), role)


def _type_terms(header, k, body):
    for row in type_rows(header, k, body):
        depth = 0
        for marker, term in pairwise(row):
            token = marker.text
            depth += token.count("<") - token.count(">")
            if (token in (":", "<", "anchored") or token == "," and depth > 0 or
                    token == "=" and header[k].text == "type"):
                yield term


def _type_instances(src, declarations, callers, aliases=False):
    """Read each projected declaration in the file that emitted it."""
    positions = defaultdict(list)
    for header, k, body in declarations:
        params = [name for _, name in parameter_tokens([t.text for t in header], header)]
        terms = _type_terms(header, k, body)
        if aliases and header[k].text == "type" and header[0].text == "private":
            terms = chain((header[k+1],), terms)
        for term in terms:
            # A file with no expansions has no origin map.
            if header[0].column == 1:
                yield term, src, term.text, term.line, term.text in params
            else:
                positions[term.line].append((term, params))
    yield from _projected_terms(src, positions, callers)


def _projected_terms(src, positions, callers):
    path = str(src.path)
    if not positions:
        return
    for caller in callers:
        home = str(caller.path)
        for index, (file, line, _, _, env) in enumerate(caller.origins.get(home, ()), 1):
            if (file or home) != path or line not in positions:
                continue
            for term, params in positions[line]:
                _, name = _name_input(src, term.start, env)
                if name:
                    bound = any(expand_name(p, env)[1] == name for p in params)
                    yield term, caller, name, index, bound


def declaration_types(src, declarations, callers):
    """Yield the free type operands in each expanded declaration."""
    for token, caller, name, index, bound in _type_instances(src, declarations, callers):
        if not bound:
            yield token, caller, name, index


def _declaration_reads(src, owner, files, declarations):
    selected = ((header, k, body) for header, k, body in declarations
                if f"{src.path}:{header[0].line}" in owner)
    for term, caller, name, index in declaration_types(src, selected, files.values()):
        site = f"{src.path}:{term.line}"
        if site in owner:
            yield site, term.start, caller, name, _expanded_uses(caller, index, owner[site]), True


def _import_types(src, names):
    for name in names:
        origin = src.bindings["syntax"][name].rpartition(":")[0]
        # A later expansion can read a type whose old name now selects a worker.
        src.catalog_aliases.setdefault(name, (name, origin))


def _type_scope(src):
    """Collect typed declarations and the generic binders shadowing a name on each row."""
    binders = {}
    typed = []
    kinds = (*TYPED, "fn", "pub", "signature", "interface", "dynamic", "impl")
    for header, k, body in src.declarations(kinds):
        if header[k].text in TYPED:
            typed.append((header, k, body))
        bound = {n for _, n in parameter_tokens([t.text for t in header], header)}
        if bound:
            for row in (header, *body):
                binders[f"{src.path}:{row[0].line}"] = bound
    return typed, binders


def _linked_reads(src):
    """Import package types read locally, excluding declaration parameters."""
    linked = set(src.bindings["linkedTypes"])
    if not linked:
        return {}
    typed, binders = _type_scope(src)
    reads = {name for _, _, name, _ in declaration_types(src, typed, (src,)) if name in linked}
    for pos, ((path, _), value) in src.trace("syntax_read"):
        if src.locate(path) == str(src.path):
            site = f"{src.path}:{src.position(pos)[0]}"
            reads.update((syntax_names(value) & linked).difference(binders.get(site, ())))
    _import_types(src, reads)
    return binders


def _syntax_reads(files, owner, words, rows, families, marks, capture, catalogs):
    selections = defaultdict(list)
    inherited, needed = defaultdict(set), defaultdict(set)
    bindings = {src: syntax_scope(src) for src in files.values()}

    def sites(src):
        linked = set(src.bindings["linkedTypes"])
        declarations = list(src.declarations(TYPED))
        opaque = {row[k+1].text for row, k, _ in declarations
                  if row[0].text == "private" and row[k].text == "variant"}
        reads = chain(_syntax_sites(src, owner, files), _declaration_reads(src, owner, files, declarations))
        for site, pos, caller, value, uses, typed in reads:
            if (term := NAME.match(src.text, pos)) and term.span() in src.bound_names:
                continue  # This site already receives the complete selected name.
            fragment = owner[site]
            names = syntax_names(value)
            selected = {n for n in names if n in bindings[caller] and
                        bindings[caller][n] != bindings[src].get(n)}
            # The draft syntax registry keeps the imported catalog even when
            # a local record of the same name supplies the selected type.
            if typed and caller is not src:
                selected.update(names & caller.local_exports & caller.hidden_catalogs.keys())
            # A package may supply the same type in both files without an import.
            if linked:
                required = (names & linked).difference(src.linked_binders.get(site, ()))
                if caller is src:
                    _import_types(src, required)
                else:
                    selected.update(required & bindings[caller].keys())
            if src.parameter_scopes:
                routes = []
                for route, env in uses:
                    for i, at in enumerate(route):
                        scope = src.parameter_scopes.get(at, {})
                        fragment.parameters.update(scope)
                        if bound := names & scope.keys():
                            selected.update(bound)
                            # Pass the actual name from the scope of its binder.
                            if any(scope[n] for n in bound):
                                route = route[:i + 1]
                            break
                    routes.append((route, env))
                uses = routes
            # A local type selection can leave the catalog in its original scope.
            if value in catalogs.operands.get((src, pos), ()):
                if caller.hidden_catalogs.get(value) == str(src.path):
                    selected.discard(value)
                elif value in selected or (value in bindings[caller] and not src.text.startswith(value, pos)):
                    caller.bindings["used"].append(value)
            if caller is not src and (private := (names & opaque & bindings[caller].keys()) - selected):
                inherited[caller].update(private)
            needed[caller].update(selected)
            yield site, pos, caller, value, selected, uses, typed

    for src in files.values():
        _field_spreads(src, owner, bindings, marks)
        for line, name in src.fragment_inputs:
            site = f"{src.path}:{line}"
            template = owner.get(site)
            if template and name in words[site] | template.default_names:
                template.share({name})
        qualified = {pos for key in ("bare_members", "member_prefixes") for pos, _ in src.trace(key)}
        qualified.difference_update(src.member_defaults)
        type_cells = {pos for pos, _ in src.type_cells}
        for site, pos, caller, value, selected, uses, typed in _member_sites(src, sites(src), families, capture, catalogs):
            fragment = owner[site]
            pasted = selected and (term := NAME.match(src.text, pos)) and "{" in term[0]
            if selected:
                for route, env in uses:
                    key, target = _name_input(src, pos, env)
                    root = _selection_root(target or "")
                    if typed:
                        root = _element_name(root)
                    # The caller's static row may fill in the tail after expansion.
                    if pasted and value in selected:
                        root = value
                    if root in selected and (key is None or key in env):
                        selections[caller].append((site, pos, target, False, [(route, env)]))
                        selected.remove(root)
            # The qualifier may have been inserted before a short code member.
            # A substituted default can also read its caller's selected family.
            if pos not in qualified and not (typed and pos in src.varying_selectors):
                selected.intersection_update((fragment.written if pasted else words[site]) | fragment.default_names)
            # A local annotation was collected with the places before :=.
            fragment.bound.difference_update(selected & fragment.declared.keys())
            # A braced formal and a literal of the same spelling may name
            # different caller types. Only the literal needs a fresh input.
            reserved = {n for n in selected if site in families and "{" + n + "}" in fragment.bound}
            if reserved:
                for t, name in _name_tokens(src, rows[site][1]):
                    if name.strip("`") in reserved:
                        _capture_name(src, fragment, t, marks)
            fragment.share(selected - reserved)
            if typed and pos in type_cells:
                # A column's default label can also denote a caller's type.
                for n in selected - fragment.bound - reserved:
                    fragment.selection_uses.setdefault(n, set()).update(route[0] for route, _ in uses)
            caller.bindings["used"].extend(sorted(selected))
    # A provider keeps the members of an opaque variant in its own scope.
    # Only the caller's independent uses need an import.
    for caller, names in inherited.items():
        names.difference_update(needed[caller], (t.text.strip("`") for t in caller.tokens))
        for _, ((path, _), value) in caller.trace("syntax_read"):
            if caller.path_for(path) == caller.path:
                names.difference_update(syntax_names(value))
        caller.bindings["used"] = [n for n in caller.bindings["used"] if n not in names]
    _caller_columns(files, owner, words, rows)
    substitutions.eager_names(files, owner, rows, catalogs, capture)
    return selections


def _joined_prefixes(owner, rows, requests, stems, arguments):
    """Carry each delayed or literal default prefix to the caller that supplied it."""
    roles = {}
    active = {site for routes in requests.values() for route in routes for site in route}

    def carry(f, src, word, key, routes):
        # A relay can forward two defaults in either order. Reuse
        # a role when both its default and caller spellings agree.
        paths = defaultdict(dict)
        for (use, *outer), value in routes.items():
            paths[use][tuple(outer)] = value
        given = {}
        for use in sorted(paths.keys() | (f.callers & active)):
            parents = paths[use]
            if () in parents:
                given[use] = parents[()]
                continue
            caller, row = rows[use]
            line = row[0].line
            col, fallback = arguments(caller)[line].get(word, (None, word))
            name = NAME.match(caller.text, caller.offset(line, col)) if col else None
            if name:
                fallback = caller.apply(name.span())
            if parents:
                given[use] = carry(owner[use], caller, fallback or word, key, parents)
            elif name:
                # Spelling a supplied prefix leaves one gap for private defaults.
                given[use] = fallback
        group = f, word, frozenset(given.items())
        if group not in roles:
            name = fresh(f.inputs | src.spellings, "prefix_" + key)
            roles[group] = f.member(name, word, given)
        return roles[group]

    for (f, span, word, key), uses in requests.items():
        stems[span] = carry(f, span[0], word, key, uses)
    for (src, start, end), spelling in stems.items():
        src.replace(start, end, spelling)


def _template_terms(site, owner, rows):
    src, row = rows[site]
    yield from _name_tokens(src, row)
    if default := next(iter(owner[site].default_sources.values()), None):
        yield from _name_tokens(*rows[f"{src.path}:{default[1].line}"])


def _caller_columns(files, owner, words, rows):
    """Pass a helper the free names that the draft resolved against its caller's loop."""
    @cache
    def arguments(caller):
        return {line: dict(pairs) for line, pairs in caller.trace("template_actuals")}

    requests, stems = defaultdict(dict), {}

    @cache
    def suffix(src, f, tail):
        key = fresh(f.inputs | src.spellings, "suffix_" + tail)
        return f.member(key, tail, {})

    loops = {str(path): src.static_scopes.values() for path, src in files.items()}

    @cache
    def visible(path, line):
        return {name for first, last, names in loops.get(path, ())
                if first.line <= line <= last.line for name in names}

    # Outside the private binder's scope a forwarded hole reads the caller's column.
    for path, src in files.items():
        for hole, calls in src.forwarded_holes.items():
            keys = {hole, hole[1:-1]}
            for line in calls:
                f = owner.get(f"{path}:{line}")
                if (f and keys & f.supplied_columns
                        and keys.isdisjoint(f.bound | f.inputs | visible(str(path), line))):
                    f.member(hole, hole, {})

    @cache
    def shadowed():
        # A literal can cross several fragments on its way to a default.
        # Index only the arguments that also spell a caller column.
        scopes = defaultdict(set)
        for calls in next(iter(files.values())).invocations.values():
            (path, line), args = calls[0]
            use = f"{path}:{line}"
            terms = {v for _, v in args if v.isidentifier()}
            for (path, line), _ in calls:
                site = f"{path}:{line}"
                names = visible(path, line)
                for term in terms:
                    if term in names or "{" + term + "}" in names:
                        scopes[use, term].add((site, term in names))
        return scopes

    @cache
    def leading(src, f, key):
        if key not in f.default_sources:
            return
        earlier, t = f.default_sources[key]
        name = earlier or t.text
        term = NAME.match(src.text, t.start)
        word = term[0]
        width = word.index("}") + 1 if t.text == "{" else len(t.text)
        tail = word[width:]
        if not name.isidentifier() or not tail or term.span() in src.bound_names:
            return
        if "{" not in tail:
            if not earlier or not any(key in omitted and (use, args[name]) in shadowed()
                                       for use, _, args, omitted in f.instances):
                return
            # An interpolated head can capture a braced column. Keep
            # the head bare and join a fixed suffix through its own input.
            role = suffix(src, f, tail)
            src.replace(t.start + width, t.start + len(word), "{" + role + "}")
        return (src, t.start, t.start + width), name

    def split_prefix(route, binder, name, key, env, omitted):
        # L can select a column while a sibling already spells Left.
        # Give each default its own prefix without changing the input L.
        callee, src = owner[route[0]], rows[route[0]][0]
        joined = {}
        for other in sorted(omitted):
            source, t = callee.default_origin(other, omitted)
            if ((other == key or env[other].isidentifier()) and (env[source] if source else t.text) == name
                    and (piece := leading(src, callee, other))):
                joined[other] = piece
        if len(joined) < 2 and not callee.default_sources[key][0]:
            return False
        # A protected binder in the helper may shadow {L}.
        provider, head = rows[binder]
        selected = "{" + name + "}"
        if (any(selected in owner[site].supplied_columns for site in route[:-1])
                and (item := columns.input_values(provider, head[0], name))):
            form, cells = item
            role = fresh(provider.spellings.copy(), "chosen_" + name)
            selected = "{" + columns.add(provider, form, role, cells).strip("{}") + "}"
        parent = owner.get(route[-1])
        bare = parent.column_names.get(name, name) if parent else name
        for other, (span, word) in joined.items():
            callee.selection_uses.setdefault(other, set())
            if bare != name and word in omitted and word != name and len(route) == 2:
                callee.member(word, name, {route[1]: bare})
            value = selected if other == key else bare
            requests[callee, span, word, other][tuple(route[1:])] = value
        return True

    def literal(use, name):
        # Preserve a supplied bare prefix when the caller also binds
        # that spelling. Its explicit {name} continues to read the row.
        parent = owner.get(use)
        if not parent or name not in words[use]:
            return
        if alias := parent.column_names.get(name):
            parent.bound.add(name)
            caller, row = rows[use]
            for t, term in _name_tokens(caller, row):
                if term == name:
                    caller.replace(t.start, t.end, alias)
        elif name not in parent.bound:
            parent.member(name, name, {})

    def components(route, calls, column, col, binder, deferred):
        # A literal and a composed name can select the same column.
        # Follow each supplied prefix to the caller who wrote it.
        wanted, joined = {column}, None
        for j, (site, use) in enumerate(pairwise(route)):
            if site not in owner:
                continue
            f, env = owner[site], dict(calls[j][1])
            omitted = next((d for at, _, _, d in f.instances if at == use), ())
            if column in omitted and env.get(column) == column and column.isidentifier():
                f.selection_uses.setdefault(column, set()).add(use)
            names = words[site] | f.default_names if omitted else words[site]
            passed = set()
            parts = defaultdict(list)
            src, row = rows[site]
            if (j == 0 and (producer := owner.get(binder))
                    and (shared := f.column_names.keys() & words[binder] - producer.bound)):
                # Both loops can select the whole name after joining it.
                for key in sorted(omitted):
                    if piece := leading(src, f, key):
                        for name in sorted(shared):
                            producer.member(name, name, {})
                        if env[key] in shared and piece[1] in env:
                            literal(route[-1], env[piece[1]])
            for t, term in _template_terms(site, owner, rows):
                in_body = t.line == row[0].line
                direct = in_body and j == 0 and t.column == col
                if "{" not in term and not direct:
                    continue
                # An explicit outer read in a helper that selects both
                # spellings needs its own input through the whole call chain.
                if (direct and term == column and term.startswith("{")
                        and {term, term[1:-1]} <= f.supplied_columns and t not in src.template_binders):
                    parts[column].append((column, (t.start, t.start + len(term))))
                    continue
                key, value = expand_name(term, env)
                # Forward the input itself when the draft had removed its
                # braces before resolving a caller's bare column.
                if (j and in_body and value in (column, joined) and value.isidentifier()
                        and key in env and term == "{" + key + "}"):
                    src.input_patterns.add(t.start)
                    src.replace(t.start, t.start + len(term), key)
                default = direct and key in omitted and term in (key, "{" + key + "}")
                selected = value in wanted and "{" in term
                if not default and not selected:
                    continue
                if key not in env:
                    if first := term.partition("{")[0]:
                        # Wrapping a literal prefix in the default would let
                        # an earlier loop substitute it before this selection.
                        parts[value].append((first, (t.start, t.end) if in_body else None))
                    continue
                source, token = f.default_origin(key, omitted)
                stem = env[source] if source else token.text
                piece = leading(src, f, key) if default else None
                if piece:
                    src.input_patterns.add(t.start)
                    joined = stem
                    stems.setdefault(*piece)
                    if len(route) > 2:
                        # A relay's inputs still have to bind before this name forms.
                        f.selection_uses.setdefault(key, set())
                    if source and stem.isidentifier() and stem != column:
                        literal(route[-1], stem)
                # A joined default may still read L{slot}ft while
                # an enclosing loop already sees the complete Left.
                if default and value != column and "{" in value:
                    if source and stem != column:
                        passed.add(stem)
                        continue
                    if not stem.isidentifier():
                        continue
                    f.selection_uses.setdefault(key, set())
                    if (piece and deferred and stem == column
                            and split_prefix(route, binder, column, key, env, omitted)):
                        return
                    value = column
                elif not selected:
                    continue
                if source:
                    passed.add(stem)
                else:
                    # A braced default selects the whole spelling.
                    root = NAME.match(src.text, token.start)[0] if stem == "{" else stem
                    parts[value].append((root, None))
            for name in sorted(wanted):
                if name in names and (name not in f.bound or name in f.declared):
                    parts[name].append((name, None))
                for root, prefix in parts.get(name, ()):
                    if prefix is None and root in omitted and env.get(root) == root and root.isidentifier():
                        f.caller_columns.setdefault(root, root)
                    yield route[j:], root, prefix, root == joined
            wanted = passed | (wanted - parts.keys())

    def role(f, src, name):
        if name not in f.caller_columns:
            reserved = {name, "{" + name + "}", "`" + name + "`"} & f.bound
            stem = name.strip("{}")
            f.caller_columns[name] = fresh(f.inputs | src.spellings, "caller_" + stem) if reserved or stem != name else name
        return f.caller_columns[name]

    # A default can join an earlier argument without selecting a column.
    # Its literal prefix must survive private names in the caller's loops.
    for f, src in {f: rows[site][0] for site, f in owner.items()}.items():
        for use, caller, env, omitted in f.instances:
            for key in sorted(omitted):
                if not (piece := leading(src, f, key)) or not f.default_sources[key][0]:
                    continue
                value = env[piece[1]]
                if value.isidentifier():
                    stems.setdefault(*piece)
                    for site, bare in sorted(shadowed().get((use, value), ())):
                        if bare:
                            literal(site, value)
                elif value.startswith("{"):
                    # A delayed prefix keeps a suffix that was joined
                    # before the caller selected its bare column.
                    _, spelling = arguments(caller)[rows[use][1][0].line][key]
                    (_, _, end), _ = piece
                    source, _ = expand_name(NAME.match(src.text, end)[0], env)
                    if (use, env.get(source)) in shadowed() and re.fullmatch(r"\{\w+\}\w+", spelling):
                        f.selection_uses.setdefault(key, set()).add(use)

    for src in files.values():
        # A selected prefix is deferred to the caller. Handle it last
        # so a later read of the complete name doesn't replace its hole.
        reads = ((tag, event) for tag in ("ambient_selection", "ambient_prefix") for event in src.trace(tag))
        for tag, ((line, col), ((file, index), (head, column))) in reads:
            if src.offset(line, col) in src.row_codes:
                continue
            path = src.locate(file)
            calls = src.invocations.get((path, index), ())
            outer = src.invocations.get((path, head), ())
            # An assignment may outlive the fragment that emitted it.
            # A later invocation needs the spelling from its own caller.
            nested = not outer or calls[-len(outer):] == outer
            depth = len(calls) - len(outer) if nested else len(calls)
            route = [f"{src.path}:{line}"] + [f"{p}:{n}" for (p, n), _ in calls[:depth]]
            file, n, _, _, env = src.origins[path][head - 1]
            binder = f"{file or path}:{n}"
            producer = owner.get(binder)
            protected = producer and "{" + column + "}" in producer.bound
            if producer and (protected or column not in producer.bound):
                provider, row = rows[binder]
                # A binder can supply the whole column or just its literal
                # prefix. Use the same alias on every row that needs it.
                for t, key in _name_tokens(provider, row):
                    if key == "in":
                        break
                    if key in producer.bound and key.startswith("{"):
                        producer.bound.add(key[1:-1])
                    if key == column and not (key.startswith("{") and key in producer.supplied_columns):
                        if not protected:
                            producer.member(key, key, {})
                        elif t.start not in provider.input_patterns:
                            provider.replace(t.start, t.end, producer.column_name(provider, key))
                    elif key != column and expand_name(key, env)[1] == column:
                        producer.bind_column(provider, t, column)
                if protected:
                    producer.bound.add(column)

            # A literal {n} can remain visible beside a private n.
            if not nested and producer and column.startswith("{") and column in producer.supplied_columns:
                stem = column[1:-1]
                if stem.isidentifier() and stem not in producer.bound:
                    producer.member(stem, stem, {})

            parent = owner.get(route[-1])
            late = tag == "ambient_prefix"
            for caller_chain, name, prefix, joined in components(route, calls, column, col, binder, late):
                value = "{" + name + "}" if late and name == column else name
                # A private binder prefix cannot supply the same literal
                # to another helper, even from a different loop.
                if parent and (name in parent.binder_prefixes or (joined and not late and name in parent.column_names)):
                    if name in parent.column_names:
                        parent.bound.add(name)
                    value = parent.column_name(rows[route[-1]][0], name)
                for body, use in reversed(list(pairwise(caller_chain))):
                    f, provider = owner[body], rows[body][0]
                    if name in f.declared:
                        f.bound.discard(name)
                    span = prefix if body == caller_chain[0] else None
                    # An inner binder can also read the caller's column.
                    key = (f.column_name(provider, name) if span and name in f.binder_prefixes
                           else role(f, provider, name))
                    if span:
                        provider.replace(*span, "{" + key + "}")
                    if key != name and not name.startswith("{") and name not in f.bound:
                        for t, word in _template_terms(body, owner, rows):
                            if word == name and t.start not in provider.input_patterns:
                                provider.replace(t.start, t.end, key)
                    fallback = "`" + name + "`" if name in f.bound else name
                    value = f.member(key, fallback, {use: value})
                    if not nested and key != name:
                        # A previously selected name must also retain its
                        # spelling on calls that supply the binding.
                        for call in f.callers:
                            f.fallbacks[key][1].setdefault(call, name)

    _joined_prefixes(owner, rows, requests, stems, arguments)

    # A caller that supplies every input reading a prefix never uses
    # its fallback. Spell it out so dependent defaults can share one gap.
    reads = defaultdict(set)
    for site, f in owner.items():
        if f.caller_columns:
            src, row = rows[site]
            for i, t in enumerate(row):
                # Ignore generated columns and protected binders.
                if t.start in src.input_patterns or (i and row[i-1] in src.template_binders):
                    continue
                if t.text in f.caller_columns:
                    reads[f, t.text].add(t.start)
    for (f, name), positions in reads.items():
        # A fresh caller input already carries the bare name. Do not
        # reintroduce a conflicting input during forwarding.
        if "{" + name + "}" in f.bound:
            f.bound.add(name)
        defaults = {k: t.start for k, (origin, t) in f.default_sources.items() if not origin and t.text == name}
        if set(defaults.values()) == positions:
            needed = {use for use, _, _, omitted in f.instances if defaults.keys() & omitted}
            fallback, given = f.fallbacks[f.caller_columns[name]]
            for use in f.callers - needed:
                given.setdefault(use, fallback)


def _name_tokens(src, row):
    end = 0
    for i, token in enumerate(row):
        if token.start < end or (i and row[i-1].text in (".", "::")):
            continue
        if name := NAME.match(src.text, token.start):
            end = name.end()
            yield token, name.group()


def _selected_binders(src, fragment, row, labels, selected, body=()):
    """Record the binding scope and expose columns selected by a caller."""
    if fragment is not None and not fragment.instances:
        return
    names = list(_name_tokens(src, row))
    if len(names) < 2:
        return

    def keyword(index, *values):
        # An input can itself name a column selected by the enclosing row.
        name = names[index][1]
        literal = fragment.keyword(name, *values) if fragment else name in values
        return literal or bool(selected) and all(
            expand_name(expand_name(name, env)[1], env)[1] in values for env in selected)

    if not keyword(0, "static"):
        return
    if ":=" in labels:
        binders = names[1:2]
    elif keyword(1, "for", "expand"):
        stop = next((i for i in range(3, len(names)) if keyword(i, "in")), 2)
        binders = names[2:stop]
    else:
        return
    head = row[0]
    at = f"{src.path}:{head.line}"
    if binders and at not in src.static_scopes:
        # A loop binds its body. A static assignment also binds the
        # following statements at its own indentation.
        indent = head.column if ":=" in labels else head.column + 1
        src.static_scopes[at] = head, substitutions.scope_end(src, row, indent), [n for _, n in binders]
    if fragment is None:
        return
    inputs = {value for _, _, args, _ in fragment.instances for value in args.values()}
    for t, name in binders:
        if name.startswith("{"):
            src.template_binders.add(t)
            fragment.supplied_columns.add(name)
        elif "{" in name and t.text not in fragment.bound:
            fragment.binder_prefixes.add(t.text)
        if name in fragment.bound:
            fragment.supplied_columns.update(args[name] for _, _, args, _ in fragment.instances if name in args)
            continue
        # Forwarding already gives this column a separate name from
        # the worker slot supplied by the implicit argument.
        if ((src.path, head.line, head.column), name) in src.forwarded_columns:
            continue
        hole = "{" + name + "}"
        # The private spelling would also hide a caller's hole read
        # after this loop ends. Check the entire written fragment.
        passed = any(call in body for call in src.forwarded_holes.get(hole, ()))
        if not passed and not any(hole in value or name in syntax_names(value) for value in inputs):
            continue
        # A nested helper can select the braced spelling independently.
        fragment.supplied_columns.add(name)
        src.replace(t.start, t.end, fragment.column_name(src, name))
        src.input_patterns.add(t.start)


def _default_sources(src, row):
    columns = {col: key for line, (key, col) in src.trace("template_formal") if line == row[0].line}
    roots, earlier = {}, {}
    key = None
    for i, token in enumerate(row):
        if token.column in columns:
            if key:
                earlier[key] = key
            key = columns[token.column]
        elif token.text == "=" and key:
            if first := next(_name_tokens(src, row[i+1:]), None):
                origin, _ = expand_name(first[1], earlier)
                roots[key] = (origin if origin in earlier else None), first[0]
    return roots


def _capture_name(src, family, t, marks, explicit=True):
    name = t.text.strip("`")
    family.share({name})
    if name in family.bound or "{" + name + "}" in family.bound:
        if name not in family.supplied_names:
            used = src.spellings | {v.strip("{}") for v in family.supplied_names.values()}
            key = "caller_" + name
            while key in used:
                key += "_"
            family.supplied_names[name] = "{" + key + "}"
            family.inputs.add(name)
        marks[src, t.start] = family, t, family.supplied_names[name]
    elif explicit or t.text.startswith("`") or src.text.startswith("{", t.end):
        marks[src, t.start] = family, t, None


def _capture_default(src, family, key, defaults, marks, explicit=True):
    key, token = family.default_origin(key, defaults)
    if key is None:
        _capture_name(src, family, token, marks, explicit)


def _field_spreads(src, owner, bindings, marks):
    # A draft struct assembled its fields in the instantiating file.
    for row, k, body in src.declarations():
        family = owner.get(f"{src.path}:{row[k].line}")
        if row[k].text != "struct" or not family:
            continue
        for fields in (row, *body):
            for dots, t in zip(fields, fields[1:]):
                if dots.text != ".." or not (raw := NAME.match(src.text, t.start)):
                    continue
                for _, caller, values, defaults in family.instances:
                    supplier, key = expand_name(raw[0], values)
                    if key not in bindings[caller] or bindings[caller][key] == bindings[src].get(key):
                        continue
                    if supplier:
                        _capture_default(src, family, supplier, defaults, marks)
                    else:
                        _capture_name(src, family, t, marks)


def _capture_parameters(src, family, parameters, names, marks):
    for _, _, values, defaults in family.instances:
        literals, arguments = defaultdict(list), defaultdict(set)
        for t, spelling in names:
            supplied, value = expand_name(spelling, values)
            if supplied:
                for key in re.findall(r"[A-Za-z_][\w.]*", value):
                    arguments[key].add(supplied)
            else:
                literals[value].append(t)
        for binder, raw in parameters:
            if NAME.match(src.text, binder.start).span() in src.bound_names:
                continue
            supplied, param = expand_name(raw, values)
            if not supplied:
                if param not in arguments:
                    continue
                _capture_name(src, family, binder, marks)
            selected = arguments[param]
            if not supplied or literals[param] or selected - defaults:
                # A dependent default follows its earlier argument. Move
                # a literal at its source so each static row keeps its value.
                for key in selected & defaults:
                    _capture_default(src, family, key, defaults, marks, False)
            # A bare default and a bare read must select the same row binder.
            for t in literals[param]:
                _capture_name(src, family, t, marks, False)


def selector_name(src, pos):
    if name := NAME.match(src.text, pos):
        return src.selector_inputs.get(pos, (name.end(), name[0]))[1]


def _name_input(src, pos, env):
    spelling = selector_name(src, pos)
    if not spelling:
        return None, None
    key, value = expand_name(spelling, env)
    return key or (value if "{" not in spelling else None), value


_WORKER_PREFIX = re.compile(r"(?:invoke[ \t]+)?(?:\w+\.)*")


def _type_roots(src, site, group, width, index):
    """Find the authored root of each type cell before enclosing rows were substituted."""
    if group and group.startswith("["):
        names = re.split(r"[\s(),]+", group[1:-1].strip("() "))
        if not all(re.fullmatch(r"\w+(?:\[\w+\])*", n) for n in names):
            return ()
    else:
        caller = src.files.get(src.path_for(site), src)
        rows = caller.bindings["tables"].get(group, src.bindings["tables"].get(group, ()))
        names = list(chain.from_iterable(rows))
    return tuple(map(_element_name, names[index::width]))


def row_path(rows):
    """Identify the enclosing checked rows starting at the outermost one."""
    return tuple((tuple(site), i, tuple(map(tuple, env))) for site, (i, env) in reversed(rows))


def _element_name(value):
    """Use the element of an array type such as T[3] for scope lookup."""
    return value.partition("[")[0]


def _selection_root(value):
    return value.partition("::")[0].partition(".")[0]


def _selector_input(src, pos, env, target, used, worker=True, call=None):
    """Follow a checked name outward through its enclosing row selections."""
    start = _WORKER_PREFIX.match(src.text, pos).end() if worker else pos
    key, value = _name_input(src, start, env)
    if worker and (value, target) in src.receiver_targets.get(pos, ()):
        target = value
    if not worker and value and (value == _selection_root(target) or _selection_root(value) == target):
        target = value
    if key in env and value == target:
        target = env[key]
    if key and worker:
        src.worker_inputs[pos] = key.strip("{}")
    tokens = src.tokens
    index = src.index_at(start)
    sites = [index]
    if key is None and value == target:
        return None, sites, env
    for s in reversed(src.selectors):
        if key not in s["fields"] or not s["first"] <= index < s["stop"]:
            continue
        index = s["selector"]
        # A binder can shadow the input that supplied its own collection.
        # Recover the enclosing bindings when they agree across iterations.
        bound = env
        before = src.selector_scopes.get((call, tokens[index].line))
        if before is not None:
            env = before
        if s["cells"]:
            field = s["fields"].index(key)
            choices = defaultdict(list)
            for row in s["cells"]:
                cell = row[field][0]
                name, value = _name_input(src, tokens[cell].start, env)
                if value in (target, _selection_root(target)):
                    choices[name].append(row)
            if not worker and len(choices) > 1:
                # A literal and a composed name can supply the same code.
                # Use the other bound names to identify the authored row.
                def active(row):
                    return all(expand_name(term[0], env)[1] == bound[k]
                               for k, (a, b) in zip(s["fields"], row) if k != key and k in bound
                               and (term := NAME.fullmatch(src.text, tokens[a].start, tokens[b].end)))

                choices = {n: rs for n, rows in choices.items() if (rs := list(filter(active, rows)))}
            key, rows = choices.popitem() if len(choices) == 1 else (None, ())
            sites = [row[field][0] for row in rows]
        else:
            sites = [index]
            key, value = _name_input(src, tokens[index].start, env)
            if value and value.isidentifier():
                used.add(value)
        if key is None:
            return None, sites, env
        target = env.get(key, key)
    return (key, sites, env) if env.get(key, key) == target else (None, (), env)


def _stage_columns(src, line, aliases):
    """Bind fresh labels on an open selector and restore its written labels inside."""
    head, last, names = src.static_scopes[f"{src.path}:{line}"]
    row = src.rows[line]
    binding = list(_name_tokens(src, row))[2:2 + len(names)]
    body = src.tokens[src.index_at(row[-1].end)]
    first = src.offset(body.line)

    def scoped(render):
        chunks, fields, values = [], [], []
        start = head.start
        for t, key in binding:
            if key in aliases:
                chunks.extend((render(start, t.start), aliases[key]))
                start = t.start + len(key)
                fields.append(render(t.start, start))
                values.append(aliases[key])
        chunks.extend((render(start, first), " " * (body.column - 1),
                       f"static expand {' '.join(fields)} in [{' '.join(values)}]\n",
                       indent(render(first, last.end), "  ")))
        return "".join(chunks)

    src.replace(head.start, last.end, scoped, order=-3)


def _nested_types(files, loops, bindings):
    """Give a shadowed type its own input from the row that selected it."""
    @cache
    def readings(src):
        return {(src.offset(*at), tuple(site), row_path(steps)): pair
                for at, (site, (steps, (_, pair))) in src.trace("inner_operand")}

    @cache
    def labels(src, site, line, path):
        _, _, keys = src.static_scopes[f"{src.path}:{line}"]
        env = bindings(src, site)
        names, inputs, written = set(), set(), {}
        for t, key in list(_name_tokens(src, src.rows[line]))[2:2 + len(keys)]:
            arg = expand_name(key, env)[1]
            spellings = {arg.strip("{}"), key.strip("{}")}
            names.update(spellings)
            if key.startswith("{") or key in env or "{" + key + "}" in env:
                inputs.update(spellings)
            _, actual = readings(src).get((t.start, site, path), (None, arg))
            written[key] = actual, spellings
        return names, inputs, written

    @cache
    def cells(src, line):
        if entry := loops.get((src.path, line)):
            _, form, _ = entry
            return {(i, key): src.tokens[a].start for i, row in enumerate(form["cells"])
                    for key, (a, _) in zip(form["fields"], row)}
        # A selected keyword can introduce a flat list of type names.
        _, _, keys = src.static_scopes[f"{src.path}:{line}"]
        row = src.rows[line]
        first = next((i for i, t in enumerate(row) if t.text == "["), len(row))
        return {(i // len(keys), keys[i % len(keys)]): t.start
                for i, (t, _) in enumerate(_name_tokens(src, row[first + 1:]))}

    def source(src, pos, site, name, steps):
        _, arg = _name_input(src, pos, bindings(src, site))
        focus = src, pos, site
        seen, overlaps, inputs = set(), set(), set()
        roots, role = {name}, None
        path = row_path(steps)
        for (at, col), (index, fields) in steps:
            reader, offset, use = focus
            take, _ = readings(reader).get((offset, use, path), (arg, None))
            path = path[:-1]
            file, line, _ = src.authored(site[0], at, col)
            home = files.get(file)
            if not home or f"{file}:{line}" not in home.static_scopes:
                continue
            origin = site[0], at
            names, supplied, written = labels(home, origin, line, path)
            overlaps.update(seen & names)
            seen.update(names)
            inputs.update(supplied)
            # An unchanged operand retains its earlier owner. An
            # explicit read uses the checked label at this header.
            if not take or role:
                continue
            fields = dict(fields)
            if take not in fields:
                take = take[1:-1] if take.startswith("{") else "{" + take + "}"
            if _element_name(fields.get(take, "")) != name:
                continue
            key = next((k for k, (v, _) in written.items() if v == take), take)
            if key not in written:
                # One generated label may have no separate token read.
                remaining = written.keys() - fields.keys()
                if len(remaining) != 1:
                    continue
                key = remaining.pop()
            roots = written[key][1]
            # A selector's cell can itself read an earlier column.
            cell = cells(home, line).get((index, key))
            earlier, value = readings(home).get((cell, origin, path), (None, None))
            if earlier and earlier != name and value == name:
                focus = home, cell, origin
            else:
                role = home, line, key
        return role, roots & overlaps & inputs

    staged = defaultdict(dict)
    used = set()

    @cache
    def project(home, line, key):
        if not used:
            used.update(all_spellings(files.values()))
        head, last, _ = home.static_scopes[f"{home.path}:{line}"]
        stem = key.strip("{}")
        alias = fresh(used, (stem if stem.isidentifier() else "selected") + "_type")
        column = columns.input_values(home, head, key)
        if column and column[1]:
            alias = columns.add(home, column[0], alias, column[1])
        else:
            staged[home, line][key] = alias
        home.type_projections[alias] = line, last.line
        return alias

    for src in files.values():
        if not src.template_lines:
            continue
        # Primitive cast heads have a builtin read where an alias at the
        # same position has a named type read.
        types = [(pos, site, name, src.type_rows.get((pos, site, name), [()]))
                 for pos, (site, name) in sorted(src.type_reads)]
        types.extend((pos, site, name, [steps])
                     for pos, (site, (steps, (name, _))) in src.trace("builtins")
                     if name in src.bindings["builtinTypes"])
        nested = {pos for pos, _, _, paths in types if any(len(p) > 1 for p in paths)}
        reads, conflicts = defaultdict(list), set()
        for pos, site, name, paths in types:
            if pos not in nested or not name.isidentifier() or src.position(pos)[0] not in src.template_lines:
                continue
            term = NAME.match(src.text, pos)
            if not term or not term[0].strip("{}").isidentifier() or term.span() in src.bound_names:
                continue
            for steps in paths:
                role, conflict = source(src, pos, site, name, steps)
                if conflict:
                    conflicts.add(term.span())
                reads[term.span()].append((site, steps, role, name))
        for span in sorted(conflicts):
            calls = []
            for site, steps, role, name in reads[span]:
                if role:
                    value = project(*role)
                else:
                    # The type read names the element of a supplied array.
                    literal = name if name in src.bindings["builtinTypes"] else f"`{name}`"
                    _, raw = _name_input(src, span[0], bindings(src, site))
                    suffix = raw[len(name):] if raw and _element_name(raw) == name else ""
                    value = literal + suffix
                calls.append((src, site, steps, value))
            src.input_patterns.add(span[0])
            src.bound_names[span] = [("selected_column", calls)]
    for (src, line), aliases in staged.items():
        _stage_columns(src, line, aliases)


def _member_owner(value):
    """A bare row name can be the operand of a later member read."""
    root = _selection_root(value)
    return root if root != value else None


def _row_selections(files, scopes, rows):
    """Recover the source cells of selected catalogs and types independently."""
    tables = {(src, pos, site, name)
              for src in files.values() for pos, (site, name) in src.trace("table_read")}
    hidden = {(file, name) for src, _, (file, _), name in tables
              if (caller := files.get(src.path_for(file))) and name in caller.hidden_catalogs}
    hidden.update((str(src.path), name) for src in files.values() for name in src.bindings["pairedCodes"])
    loops = {(src.path, src.tokens[loop["head"]].line):
             (src, loop, {key: j for j, key in enumerate(loop["fields"])})
             for src in files.values() for loop in src.selectors}

    def bindings(src, site):
        path, line = site
        origins = src.origins.get(src.locate(path))
        return origins[line - 1][4] if origins else {}

    # A row can select another column. Follow the draft's second read
    # before matching the selected type to the cell that supplied it.
    roots_for = cache(_type_roots)
    rereads = defaultdict(dict)
    for src in files.values():
        for at, (site, (steps, (_, (column, value)))) in src.trace("inner_operand"):
            if column:
                rereads[src, src.offset(*at), tuple(site), _element_name(value)][row_path(steps)] = column

    def selected_cells(src, pos, site, name, value, paths, root):
        typed = root is _element_name
        # The draft records the selected rows from innermost to outermost.
        # A helper can receive a column bound by another fragment's row.
        for steps in paths:
            column = value
            reader, focus, use = src, pos, site
            for j, ((at, col), (i, fields)) in enumerate(steps):
                take = None
                if typed and (candidates := rereads.get((reader, focus, use, name))):
                    route = row_path(steps[j:])
                    take = candidates.get(route)
                    column = take or column
                selected = dict(fields).get(column)
                if not selected or root(selected) != name:
                    continue
                file, header, _ = src.authored(site[0], at, col)
                if not (entry := loops.get((file, header))):
                    break
                home, loop, positions = entry
                producer = scopes.get(f"{file}:{header}")
                if column not in positions:
                    # The checked name can bind a literal in another row's selector.
                    env = bindings(src, (site[0], at))
                    for t, key in _name_tokens(home, home.rows[header]):
                        if key in positions and expand_name(key, env)[1] == column:
                            if typed and producer and column not in producer.bound:
                                producer.bind_column(home, t, column)
                            column = key
                            break
                index = positions.get(column)
                if loop["cells"]:
                    if index is None:
                        break
                    first, _ = loop["cells"][i][index]
                    offset = home.tokens[first].start
                else:
                    offset = home.tokens[loop["selector"]].start
                    if producer:
                        home.varying_selectors.add(offset)
                owner = site[0], at
                yield (home, offset), owner
                _, column = _name_input(home, offset, bindings(home, owner))
                if typed and column:
                    # Keep the whole column. Guards can skip some of its reads.
                    if not loop["cells"] and index is not None:
                        if roots := roots_for(home, site[0], column, len(loop["fields"]), index):
                            loop.setdefault("type_columns", {}).setdefault(owner, {})[index] = roots
                            column = roots[i]
                    column = _element_name(column)
                    if take:
                        reader.type_operands[focus, use, route] = column
                reader, focus, use = home, offset, owner

    def supplied(src, pos, site, name, env, paths, root=str):
        # In a helper the checked table can belong to a forwarded
        # expression or to the selected row of an enclosing fragment.
        key, value = _name_input(src, pos, env)
        if key in env and "[" in value and name in syntax_names(value):
            use = f"{src.path}:{src.position(pos)[0]}"
            for (p, line), args in src.invocations.get(site, ()):
                if use in scopes:
                    home, _ = rows[use]
                    bindings = dict(args)
                    for term, raw in _template_terms(use, scopes, rows):
                        if (columns.OPEN_INDEX.match(home.text, term.start + len(raw))
                                and expand_name(raw, bindings)[1] == name):
                            yield (home, term.start), site
                use = f"{p}:{line}"
        yield from selected_cells(src, pos, site, name, value, paths, root)

    reads = defaultdict(set)
    for src in files.values():
        # Keep the selected declaration with its supplying cell. Use type cells
        # only for scope resolution to avoid rewriting a layout at that site.
        # Renamed groups already supply a separate syntax argument per row.
        bound = {start for start, _ in src.bound_names}
        for pos, (site, (file, name, decl, steps)) in tuple(src.trace("signature_read")):
            if steps and pos not in bound:
                env = bindings(src, site)
                for (home, offset), at in supplied(src, pos, site, name, env, (steps,)):
                    home._traces.setdefault("signature_read", []).append((offset, (at, (file, name, decl, ()))))
        for (pos, site, name), paths in src.type_rows.items():
            if any(paths) and pos not in src.row_codes and (src, pos, site, name) not in tables:
                env = bindings(src, site)
                root = _element_name if (pos, (site, name)) in src.type_reads else str
                for (home, offset), at in supplied(src, pos, site, name, env, paths, root):
                    home.type_cells[offset, (at, name)] = None

        # A collection read already resolved any row binder. Keep that name.
        collections = set()
        for (line, col), (name, _) in src.trace("collection_reads"):
            collections.add((line, col))
            reads[src, src.offset(line, col)].add(name)
        for (line, col), name in src.trace("selector_reads"):
            if (line, col) not in collections:
                reads[src, src.offset(line, col)].add(name)
        cells = {first for loop in src.selectors for row in loop["cells"] for first, last in row if first != last}
        for pos, (site, name) in dict.fromkeys(src.trace("catalog_read")):
            env = bindings(src, site)
            table = (src, pos, site, name) in tables
            if not table and (site[0], name) in hidden:
                continue  # A code read has its own issuer even if the table needs an alias.
            paths = src.type_rows.get((pos, site, name), ())
            root = _selection_root if table else _member_owner
            if (table or any(paths)) and (uses := dict.fromkeys(
                    supplied(src, pos, site, name, env, paths, root))):
                for (home, offset), at in uses:
                    home._traces.setdefault("syntax_read", []).append((offset, (at, name)))
                    reads[home, offset].add(name)
                continue
            if cells:
                # A row cell can carry a whole code expression. Edit its
                # catalog in the cell instead of replacing the loop binder.
                _, sites, _ = _selector_input(src, pos, env, name, set(), worker=False)
                if selected := cells.intersection(sites):
                    for i in selected:
                        reads[src, src.tokens[i].start].add(name)
                    continue
            reads[src, pos].add(name)
    for (src, _), names in reads.items():
        src.bindings["used"].extend(sorted(names.intersection(src.bindings["syntax"])))
    _nested_types(files, loops, bindings)
    return columns.Catalogs(files, reads)


def _captured_name(scopes, rows):
    # Carry the binding through intermediate expansions. A literal in a
    # relay would get the relay's scope instead of the original caller's.
    shared = {}

    def prefix(src, fragment, text, routes, stem="prefix_"):
        if text in fragment.inputs and {r[0] for r in routes} <= fragment.selection_uses.get(text, set()):
            return text
        if role := fragment.caller_columns.get(text):
            if all(r[0] in fragment.fallbacks[role][1] for r in routes):
                return role
        group = fragment, text, frozenset(routes)
        if group not in shared:
            sites = defaultdict(set)
            for use, *parents in routes:
                sites[use].add(tuple(parents))
            values = {site: prefix(rows[site][0], scopes[site], text, callers, stem) if () not in callers else text
                      for site, callers in sorted(sites.items())}
            role = fresh(fragment.inputs | src.spellings, stem + _element_name(text))
            shared[group] = fragment.member(role, text, values)
        return shared[group]

    return prefix


def _skipped_workers(workers, selections):
    """Keep a skipped worker or its default in the importing caller's scope."""
    from .calls import skipped_target_indices

    for provider in workers.origins:
        for _, row in provider.skipped_calls:
            site = f"{provider.path}:{row[0].line}"
            fragment = workers.families.get(site)
            if fragment is None:
                continue
            for i in skipped_target_indices(row):
                pos = row[i].start
                for use, caller, env, _ in fragment.instances:
                    _, name = _name_input(provider, pos, env)
                    if workers.from_caller(caller, provider, fragment, name):
                        selections[caller].append((site, pos, name, True, [((use,), env)]))


def _selected_names(foreign, selections, scopes, rows, marks, prefix, labels):
    """Keep selected names in each caller's scope, including omitted inputs."""
    prefixes = defaultdict(set)
    actuals = {f"{src.path}:{at}": dict(args) for src in {p for p, _ in rows.values()}
               for at, args in src.trace("template_actuals")}
    defaults = defaultdict(set)

    def select(fragment, key, route):
        """Follow a forwarded name to the first caller that used a default."""
        use, *parents = route
        col, value = actuals[use].get(key, (None, ""))
        if col is None:
            fragment.share({key})
            fragment.selection_uses.setdefault(key, set()).add(use)
            if parents and _element_name(value).isidentifier():
                defaults[fragment, key, value, use].add(tuple(parents))
            return
        if parents:
            src, row = rows[use]
            pos = src.offset(row[0].line, col)
            if not src.text.startswith("..", pos):
                key, spelling = _name_input(src, pos, {})
                if key is None and spelling:
                    i = src.index_at(pos)
                    prefixes[src, scopes[use], i].add(tuple(parents))
            if key and key.isidentifier():
                select(scopes[use], key, parents)

    for caller in dict.fromkeys([*foreign, *selections]):
        path = str(caller.path)
        calls = foreign[caller]
        starts = {}
        for site in {line for line, _ in calls}:
            provider, row = rows[site]
            # The right parallel worker can follow a multiline operand list.
            for i, depth in provider.call_positions(row[0].line):
                line = provider.tokens[i].line
                if not depth and line != row[0].line:
                    starts[f"{provider.path}:{line}"] = site
        used, missing = set(), calls.copy()
        names = {name for _, name in calls}
        targets = selections[caller]
        qualified = {(line, col, key) for line, (col, (key, _)) in caller.trace("qualified_worker")}
        for index, (col, (target, _)) in caller.trace("worker_target"):
            written = target.partition("<")[0]
            target = caller.qualified_symbols.get(written, written)
            if target not in names:
                continue
            file, line, column = caller.authored(path, index, col)
            site = f"{file}:{line}"
            site = starts.get(site, site)
            if (site, target) in calls:
                pos = rows[site][0].offset(line, column)
                uses = list(_expanded_uses(caller, index, scopes[site]))
                if uses:
                    missing.discard((site, target))
                    if (index, col, written) in qualified:
                        continue  # The syntax role refers to the interface itself.
                    # Resolve an imported worker at the module qualifier.
                    targets.append((site, pos, written, target == written, uses))
        for site, pos, target, worker, uses in targets:
            provider = rows[site][0]
            fragment = scopes[site]
            if not worker and pos in provider.row_codes:
                continue  # The selected row carries the caller's catalog.
            if worker:
                start = _WORKER_PREFIX.match(provider.text, pos).end()
                term = NAME.match(provider.text, start)
                if term and (term.span() in provider.bound_names or
                             provider.supplied_method(pos, start, term[0]) or
                             (term[0] != target and term[0] in fragment.inputs & fragment.syntax)):
                    continue  # The caller supplies this worker explicitly.
            for route, env in uses:
                use = route[0]
                key, sites, env = _selector_input(provider, pos, env, target, used, worker, use)
                if worker and pos in provider.row_workers:
                    continue  # The caller supplies the complete row.
                given = actuals[use]
                # A default supplied by an earlier input already follows that
                # input's scope. A list can carry a different scope per cell.
                while key in given and given[key][0] is None:
                    earlier, token = fragment.default_sources.get(key, (None, None))
                    if not earlier:
                        # In rows=T{given}, T selects the scope of the composed default.
                        if token and _name_input(provider, token.start, env) == (None, env[key]):
                            i = provider.token_index[token.start]
                            key, sites = None, [i]
                        break
                    if env[key].startswith("[") and env[key] not in (env[earlier], f"[{env[earlier]}]"):
                        break
                    key = earlier
                if key is None and sites:
                    for i in sites:
                        prefixes[provider, fragment, i].add(route)
                    continue
                if key is None or (key in env and key not in given):
                    provider.review(pos, f"Pass the caller's '{target}' as a template input")
                else:
                    select(fragment, key, route)
                    if "{" + key + "}" in given and (key not in given or given[key][0] is None):
                        for i in sites:
                            _capture_name(provider, fragment, provider.tokens[i], marks)
        for site, target in sorted(missing):
            provider, row = rows[site]
            provider.review(row[0].start, f"Pass the caller's '{target}' as a template input")
        caller.bindings["used"].extend(sorted(used))

    for fragment, key, route in labels:
        select(fragment, key, route)
    for (fragment, key, value, site), routes in defaults.items():
        role = prefix(rows[site][0], scopes[site], value, routes)
        fragment.member(key, value, {site: role})
    return prefixes


def _member_defaults(src, fragments, scopes):
    """Give each reader the member or caller place selected by the draft."""
    profiles = {}
    for pos, (name, value, calls) in src.member_defaults.items():
        line = src.position(pos)[0]
        header = src.template_lines.get(line, line)
        profiles.setdefault((header, name, value), (pos, {}))[1].update(calls)
    for (header, name, value), (pos, calls) in profiles.items():
        fragment = fragments[f"{src.path}:{header}"]
        fragment.default_names.update(syntax_names(value))

        def bind(owner, uses):
            # The same expand line can run inside several family instances.
            # Reuse a varying family argument when it selected every member.
            matches, groups = [], defaultdict(list)
            for actual, path in uses:
                for i, ((file, row), bindings) in enumerate(path):
                    call = f"{src.locate(file)}:{row}"
                    if call in owner.callers:
                        root, sep, suffix = actual.partition("::")
                        args = dict(bindings)
                        matches.append({k + sep + suffix for k in args.keys() | owner.code_selectors
                                        if expand_name(k, args)[1] == root})
                        groups[call].append((actual, path[i+1:]))
                        break
                else:
                    src.review(pos, "pass the selected member explicitly at each expansion")
                    return name
            common = set.intersection(*matches)
            if common and len({actual for actual, _ in uses}) > 1:
                if owner is fragment:
                    return owner.member(name, min(common), {})
                return min(common)
            overrides = {}
            for call, parents in groups.items():
                choices = {v for v, _ in parents}
                if choices == {value}:
                    continue
                if parent := scopes.get(call):
                    overrides[call] = bind(parent, parents)
                elif len(choices) == 1:
                    overrides[call] = choices.pop()
                else:
                    src.review(pos, "pass the selected member explicitly at each expansion")
            return owner.member(name, value, overrides)

        bind(fragment, [(actual, src.invocations[site]) for site, actual in sorted(calls.items())])


def _needs_full_name(src, name, callee, declared):
    if not callee or callee == name:
        return False
    if callee in declared[src]:
        return True
    if ["calls", name, callee] in src.bindings["selected"]:
        return False
    visible = dict(src.bindings["callees"])
    return callee in visible and visible[callee] != visible.get(name)


def _worker_name(name, callee, qualified, quote):
    if callee != name and qualified:
        return callee
    return f"`{name}`" if quote else name


def _lexical_workers(files, scopes, operations, declared, origins, owner, names):
    """Keep the separate decisions made at each use of a rebound syntax input."""
    sources = defaultdict(list)
    rebound = {}
    routed = defaultdict(list)
    workers = defaultdict(set)
    for src in files.values():
        for pos, worker in src.trace("worker"):
            site = f"{src.path}:{src.position(pos)[0]}"
            token = NAME.match(src.text, pos)
            scope = scopes.get(site)
            if scope and token and "{" in token[0]:
                # Another static arm may declare the complete name literally.
                scope.shared.add(worker.name)
                # A calling fragment may supply the worker's prefix as a default.
                parents = (scopes.get(f"{p}:{line}") for (p, line), _ in src.enclosing(worker.site, pos))
                _share_place_prefix(src, scope, pos, worker.site, worker.name, filter(None, parents))
            workers[scope, worker.name].add(token[0] if token else None)
    resolved = defaultdict(set)
    # Two uses can have the same argument site but different workers in the body.
    for src, calls in operations.items():
        for key, uses in calls.items():
            _, site, name, callee, closure, quote = key
            for (path, line, col), rows in uses:
                provider = files.get(path)
                if not provider:
                    continue
                at = provider.offset(line, col)
                term = NAME.match(provider.text, at)
                if not term:
                    continue
                body = f"{path}:{line}"
                scope = scopes.get(body)
                holes = re.findall(r"\{(\w+)\}", term[0])
                formal = holes[0] if holes else term[0].strip("`")
                composed = bool(holes and term[0] != "{" + formal + "}")
                i = provider.index_at(at)
                selector = next((s for s in reversed(provider.selectors) if s["first"] <= i < s["stop"]
                                 and formal in {f.strip("{}") for f in s["fields"]}), None)
                caller = files[src.path_for(site[0])]
                linked = not closure and (callee in caller.catalog_aliases or callee in caller.selected_types)
                moved = closure and name != callee and (scope, name) in workers
                local = scope and closure and ((scope, callee) in workers or moved)
                if selector:
                    binding = provider, selector["selector"], formal
                    if scope and name in scope.declared:
                        scope.share_local(name)
                elif scope and (linked or local or any(formal in args for _, _, args, _ in scope.instances)
                                or composed and any(k == formal for _, (_, cells) in rows for k, _ in cells)):
                    # A static assignment in this fragment can supply the
                    # suffix of a worker declared by the importing caller.
                    binding = scope, formal
                else:
                    continue
                # A call assembled like its local binder already has that
                # binder's scope. A separate row column would lose the scope.
                same = local and name == callee and workers[scope, name] == {term[0]}
                if local and not same:
                    scope.share_local(callee)
                alias = name != callee and any(_needs_full_name(s, name, callee, declared) for s in (src, caller))
                origin = None if local else origins[caller].get(callee)
                foreign = bool(origin and origin != origins[provider].get(callee))
                explicit = foreign and (composed or not selector) and (quote or name != callee)
                if (origin and not explicit and body in owner and
                        (selector or holes or formal in scope.default_sources)):
                    for route, env in _expanded_uses(caller, site[1], scope):
                        if foreign or len(route) > 1:
                            routed[provider, body, at, route[0]].append(
                                (foreign, caller, route, env, rows if selector else ()))

                if selector and explicit:
                    # Pass foreign selections in the row from the caller that owns the worker.
                    rebound[binding] = "selected_worker"
                elif linked or explicit or closure or (composed and (alias or quote)):
                    rebound.setdefault(binding, "worker")
                selected = closure and not same and (not local or formal in scope.default_sources)
                target = _worker_name(name, callee, closure or alias, quote or explicit or selected)
                importer = caller if alias and not closure else None
                needed = target != name or (composed and not same)
                sources[provider, term.span(), binding].append((src, key, rows, target, importer, needed))

    # Once a relay passes a caller's prefix, its default would resolve in
    # the relay. Other callers may import the original provider's worker.
    for (provider, body, at, _), uses in routed.items():
        if not any(foreign for foreign, *_ in uses):
            continue
        for _, caller, route, env, rows in uses:
            if rows:
                env = env | {k: v for _, (_, cells) in reversed(rows) for k, v in cells}
            _, value = _name_input(provider, at, env)
            names[caller].append((body, at, value, True, [(route, env)]))

    for (provider, span, binding), uses in sources.items():
        if binding not in rebound:
            continue
        selections = []
        required = False
        for src, key, rows, target, importer, needed in uses:
            site = key[1]
            resolved[src].add(key)
            required |= needed
            if importer:
                importer.worker_imports.add(target)
            selections.append((src, site, rows, target))
        if required:
            provider.bound_names[span] = [(rebound[binding], selections)]
    for src, selected in resolved.items():
        for key in selected:
            del operations[src][key]


def _type_reads(files):
    """Follow declarations and evaluated type operands through each expansion."""
    for src in files.values():
        declarations, binders = _type_scope(src)
        catalogs = set(src.trace("catalog_read"))
        catalogs.difference_update((pos, (site, name)) for pos, (site, (name, (_, product)))
                                   in src.trace("row_collection") if product)
        for read in chain(src.trace("syntax_read"), src.trace("type_part")):
            pos, ((path, index), value) = read
            name = value.partition("<")[0].partition(".")[0]
            if read in catalogs or not name.isidentifier():
                continue
            path = src.locate(path)
            params = binders.get(f"{src.path}:{src.position(pos)[0]}", ())
            rows = src.origins.get(path)
            env = rows[index - 1][4] if rows and params else {}
            bound = any(expand_name(p, env)[1] == name for p in params)
            yield (src, pos), (path, index, name, bound)
        for term, caller, name, index, bound in _type_instances(src, declarations, files.values(), aliases=True):
            yield (src, term.start), (str(caller.path), index, name, bound)


def _bind_stage(src, line, span, storage, sites):
    """One staged word can join the last input field and the first output field."""
    bound = {key for _, _, env in src.frame_rows.get(line, ()) for key in env}
    bound.update(k for _, rows, _ in sites for _, (_, env) in rows for k, _ in env)

    def field(n):
        return f"`{n}`" if n in bound else quote_place(n)

    layouts = {tuple(fields) for _, _, fields in sites}
    if not storage and len(layouts) == 1:
        src.replace(*span, ", ".join(map(field, layouts.pop())))
        return
    kind = "frame_storage" if storage else "selected_frame"
    widths = {len(fields) for fields in layouts}
    columns = []
    if len(widths) > 1:
        src.frame_variants[span] = line
        columns.append(("frame_arity", [(src, at, row, str(len(fs))) for at, row, fs in sites]))
    # The shorter branch never uses the trailing syntax arguments.
    for i in range(max(widths)):
        columns.append((kind, [(src, at, row, field(fs[min(i, len(fs) - 1)])) for at, row, fs in sites]))
    src.bound_names[span] = columns


def _bind_frames(files):
    from .calls import frame_calls, staged_frame
    from .numbers import observed_instance

    layouts = {(str(s.path), n): a for s in files.values() for n, a in s.frame_aliases.items()}
    places = {src: {src.tokens[i + 1]: (line, src.tokens[i].start, staged_frame(src, i))
                    for line, _, markers in frame_calls(src) for i in markers}
              for src in files.values() if layouts or src.frame_slots or src.trace("frame_operands")}
    bodies = {(src.path, line) for src, terms in places.items() for line, _, _ in terms.values()}
    if not layouts and not bodies:
        return
    for caller in files.values():
        for index, (col, (_, rows)) in caller.trace("worker_target"):
            if not rows:
                continue
            site = str(caller.path), index
            file, line, _ = caller.authored(*site, col)
            if (file, line) in bodies:
                # Fragment substitution preceded static expansion. An outer
                # binder of the same name cannot override a literal argument.
                args, _ = observed_instance(caller, *site)
                static = {k: v for _, (_, cells) in reversed(rows) for k, v in cells}
                env = static | {k: expand_name(v, static)[1] for k, v in args.items()}
                files[file].frame_rows.setdefault(line, []).append((site, rows, env))

    reads = []
    for src, terms in places.items():
        if not layouts and not terms:
            continue
        fragments = {row[0].line for _, _, body in src.declarations({"fragment"}) for row in body}
        positions = defaultdict(list)
        uses = {term: [] for term in chain(src.frame_masks.values(), terms)}
        for term in uses:
            positions[term.line].append((term, ()))
        for term, caller, name, index, _ in _projected_terms(src, positions, files.values()):
            uses[term].append(((str(caller.path), index), (), name))
        selections = defaultdict(dict)
        for pos, (at, (selected, name)) in src.trace("frame_selection"):
            site = src.locate(at[0]), at[1]
            rows = tuple((tuple(loc), i) for loc, (i, _) in selected)
            selections[tuple(pos)][site, rows] = site, selected, name
        for term, samples in uses.items():
            line, marker, staged = terms.get(term, (None, None, False))
            rows = src.frame_rows.get(line)
            if rows:
                samples = [(at, selected, _name_input(src, term.start, env)[1]) for at, selected, env in rows]
            storage = line in fragments and bool(samples)
            if staged:
                # Some rows selected the other arm of a static branch.
                seen = selections[term.line, term.column]
                # An outer loop sees the input before the inner row binds it.
                outer = {(at, ids[1:]) for at, ids in seen}
                hidden = [site for key, site in seen.items() if key not in outer]
                sites = samples + hidden if rows else hidden or samples
                sites = sites or [((str(src.path), term.line), (), term.text)]
                fields = [(at, row, n, files[Path(at[0])].frame_slots.get(n)) for at, row, n in sites]
                if any(fs for _, _, _, fs in fields):
                    # A skipped row may refer to an undeclared layout.
                    selected = [(at, row, fs or [f"`%{n}`"]) for at, row, n, fs in fields]
                    span = marker, NAME.match(src.text, term.start).end()
                    _bind_stage(src, line, span, storage, selected)
                    continue
            if storage or rows:
                if not storage and not any((at[0], n) in layouts for at, _, n in samples):
                    continue
                # A fragment's caller supplies the entire operand, including the marker.
                start, prefix, kind = (marker, "%", "frame_storage") if storage else (term.start, "", "selected_frame")
                span = start, NAME.match(src.text, term.start).end()
                calls = [(src, at, selected, prefix + layouts.get((at[0], n), n)) for at, selected, n in samples]
                src.bound_names[span] = [(kind, calls)]
            else:
                for (path, index), _, name in samples or [((str(src.path), term.line), (), term.text)]:
                    reads.append(((src, term.start), (path, index, name, False)))
    _bind_roles(layouts, reads, "selected_frame")


def _bind_roles(renamed, reads, kind, applications=()):
    """Supply a renamed declaration in the scope of each expansion."""
    def targets():
        for site, (path, index, name, bound) in reads:
            target = renamed.get((path, index, name)) or (None if bound else renamed.get((path, name)))
            yield site, path, index, name, target, ()

    if renamed:
        _bind_reads(targets(), kind, renamed, applications)


def _bind_reads(reads, kind, renamed, applications=(), *, whole=()):
    choices, changed = defaultdict(lambda: defaultdict(list)), set(whole)
    for site, path, index, name, target, paths in reads:
        # Group reads carry the rows of this occurrence. Types share src.type_rows.
        choices[site][path, index, target or name, name].extend(paths)
        if target:
            changed.add(site)
    for src, pos in sorted(changed, key=lambda k: (k[0].path, k[1])):
        # Scalar applications also have worker observations. Bind them once.
        if (src.path, *src.position(pos)) in applications:
            continue
        span = NAME.match(src.text, pos).span()
        rows = sorted(choices[src, pos])
        name = rows[0][2]
        raw = src.text[slice(*span)].strip("`")
        if kind == "selected_group":
            # A shared literal must get its name from the caller even if all
            # instances agree. Otherwise it binds in the defining family.
            literal = any(n == raw and src.invocations.get((path, i)) for path, i, _, n in rows)
            suffixes = {target.removeprefix(n) for _, _, target, n in rows}
            if (src, pos) not in whole and not literal and len(suffixes) == 1:
                if raw.isidentifier() and any(n != raw for _, _, _, n in rows):
                    raw = "{" + raw + "}"
                src.replace(*span, raw + suffixes.pop())
                continue
        if renamed.get((str(src.path), raw)) == name and all(
                path == str(src.path) and value == name for path, _, value, _ in rows):
            src.replace(*span, name)
        else:
            calls = [(src, (path, i), selected, target) for path, i, target, source in rows
                     for selected in choices[src, pos][path, i, target, source]
                     or src.type_rows.get((pos, (path, i), source), ((),))]
            src.bound_names[span] = [(kind, calls)]


def _select_templates(files, targets, rows, scopes):
    """Supply the selected declaration through each enclosing expansion."""
    from .numbers import instance_arguments, observed_instance

    requests = defaultdict(dict)
    for caller in files.values():
        for (name, issuer), sites in caller.template_uses.items():
            for site in sites:
                src, row = rows[site]
                if call := src.shared_calls.get(row[0].line):
                    alias = targets.get(site, {}).get((str(caller.path), name), name)
                    call.names.setdefault((name, issuer), set()).add((caller.path, alias))
                first = row[templates.target_start(row)]
                if first.text != "{" and not src.text.startswith("{", first.end):
                    continue
                # A composed name inherits the scope of its leading part.
                caller.worker_imports.add(name)
                if caller is not src and issuer != str(src.path):
                    targets[site].setdefault((str(caller.path), name), name)
    for site, aliases in targets.items():
        src, row = rows[site]
        term = NAME.match(src.text, row[templates.target_start(row)].start)
        scope = scopes.get(site)
        own = aliases.get((str(src.path), term[0]))
        if own and not scope:
            src.replace(*term.span(), own)
            continue
        choices = defaultdict(set)
        for at, stack in src.invocations.items():
            if any(f"{file}:{line}" == site for (file, line), _ in stack):
                _, use = observed_instance(src, *at, pos=term.start(), rows=())
                _, name = expand_name(term[0], dict(use.bindings) | dict(use.local))
                choices[use].add(aliases.get((src.locate(at[0]), name), name))
        requests[src][term.span()] = term.start(), "selected_template", choices
    for src, inputs in requests.items():
        for span, name in instance_arguments(src, inputs, caller_scope=True, unused="_").items():
            src.replace(*span, name)


def _authored_workers(src):
    unit = getattr(src, "module_prefix", "")
    return {p["name"]: p["sourceName"].removeprefix(unit) for p in src.procedures
            if p["origin"] == str(src.path)}


def _signature_sites(src):
    prefixes = {(pos, path, i): prefix for pos, (path, i, prefix) in src.trace("signature_scope")}
    for pos, (path, i, *_) in src.trace("signatures"):
        rows = src.origins.get(path)
        env = rows[i - 1][4] if rows else {}
        if name := _name_input(src, pos, env)[1]:
            yield pos, path, i, name.strip("`"), prefixes.get((pos, path, i), "")


def _caller_group(src, line, path, declaration):
    scope, start = (src.authored(path, *declaration)[:2] if declaration
                    else (src.path_for(path), 0))
    return scope != src.path or start > line


def _input_names(files, callers, published, reserved):
    """Supply each input group where the draft selected its declaration."""
    hidden, imports = set(), {}
    for src in callers:
        here = str(src.path)
        for name in sorted(src.local_inputs):
            if (group := src.bindings["publishedInputs"].get(name)) and group[0] != here:
                imports[src, name] = group[0]
            if name not in published(src):
                continue
            if name not in src.local_exports:
                hidden.add((src, name))
            elif published(src)[name] - {here} and (
                    isinstance(src.bindings["syntax"].get(name), list) or name in dict(src.templates)):
                src.review(0, f"rename the public signature or reexport named {name}")

    # A joined group takes its scope from the first piece. Pass the entire
    # name when the draft selected a declaration in the enclosing caller.
    whole = set()
    for src in files.values():
        for pos, (use, (file, _, declaration, _)) in src.trace("signature_read"):
            raw = NAME.match(src.text, pos)[0]
            if ("{" in raw and not raw.strip("{}").isidentifier() and src.enclosing(use)
                    and _caller_group(src, src.position(pos)[0], file, declaration)):
                whole.add((src, pos))
    if not hidden and not imports and not whole:
        return

    declarations = defaultdict(set)
    if hidden:
        for src in files.values():
            for name, site in src.bindings["localInputs"].items():
                path, line, column = src.authored(src.path, *site)
                home = files[path]
                declarations[home, home.offset(line, column)].add((src, name))

    @cache
    def imported(src, name):
        alias = fresh(reserved(src), name + "_import")
        src.catalog_aliases[alias] = name, imports[src, name]
        return alias

    def reads():
        renamed = {}
        for site, group in declarations.items():
            if hidden.isdisjoint(group):
                continue
            # Keep the reexport's name. Rename the entire generated series together.
            suffix = "_inputs"
            while any(name + suffix in reserved(src) for src, name in group):
                suffix += "_"
            for src, name in group:
                if name not in src.local_exports:
                    alias = renamed[src, name] = fresh(reserved(src), name + suffix)
                    src.local_inputs.remove(name)
                    src.local_inputs.add(alias)
                i, _ = src.bindings["localInputs"][name]
                yield site, str(src.path), i, name, renamed.get((src, name)), ()
        for src in files.values():
            for pos, ((file, i), (_, name, site, steps)) in src.trace("signature_read"):
                caller = files[Path(src.locate(file))]
                target = renamed.get((caller, name)) if site else None
                if not site and (caller, name) in imports and name in caller.local_inputs:
                    # Direct uses can qualify the group. Shared syntax needs its caller's name.
                    if src is not caller or not src.text.startswith(name, pos):
                        target = imported(caller, name)
                yield (src, pos), str(caller.path), i, name, target, (steps,)

    _bind_reads(reads(), "selected_group", {}, whole=whole)


def _linked_names(files, declared, casts):
    """Keep a worker distinct from other declarations selected in the same caller."""
    selected, renamed, targets = {}, {}, defaultdict(dict)
    callers = [src for src in files.values()
               if src.imports or src.libraries or src.dependency_routes or src.frame_issuers or src.bindings["selected"] or
               src.private_types & (declared[src] | src.package_workers.keys())]
    @cache
    def reserved(src):
        taken = declared[src] | src.local_inputs | set(src.bindings["used"]) | src.unquoted_names()
        taken.update(n for _, names in src.bindings["exports"] for n in names)
        return taken

    @cache
    def type_reads():
        return list(_type_reads(files))

    @cache
    def type_uses():
        names = {(path, name) for _, (path, _, name, bound) in type_reads() if not bound}
        for src in files.values():
            names.update((str(src.path), n) for kind, short, full in src.bindings["selected"]
                         if kind == "types" for n in (short, full))
        return names

    @cache
    def published(src):
        from .imports import _visible
        return _visible(str(src.path), dict(src.bindings["exports"]), dict(src.bindings["reexports"]))

    _input_names(files, callers, published, reserved)
    if not callers:
        return selected, renamed, targets

    # A template can spell the operation in a different file from the
    # expansion that chose its target.
    called = defaultdict(set)
    applications = set()
    for src in files.values():
        for (_, site, name, body, _), (_, aliases, _) in src.worker_uses.items():
            if (body, site, name) in casts:
                applications.add(body)
            else:
                for callee, closure in aliases:
                    if not closure:
                        called[src.locate(site[0]), callee].add(src)

    def syntax_file(site):
        return site.rpartition(":")[0] if isinstance(site, str) else site[0]

    def name_owner(src, name, origin):
        if name in declared[src] or name in src.local_inputs:
            return str(src.path)
        issuers = published(src).get(name, ())
        if len(issuers) == 1:
            return next(iter(issuers))
        if name in src.private_types:
            return str(src.path)
        if site := src.bindings["syntax"].get(name):
            file = syntax_file(site)
            # An unused dependency type leaves the name free. A sibling already occupies it.
            if (name in src.frame_issuers and isinstance(site, str)
                    and file not in src.sources and (str(src.path), name) not in type_uses()):
                return src.frame_issuers[name]
            return file or origin
        if name in src.frame_issuers:
            worker = dict(src.bindings["origins"]).get(name)
            return worker if worker in src.sources else src.frame_issuers[name]
        return origin

    def private_name(src, name, issuer, keep, kind):
        alias = fresh(reserved(src), name + "_" + kind)
        src.catalog_aliases[alias] = name, issuer
        if keep != str(src.path):
            src.catalog_aliases[name] = name, keep
        return alias

    def template_bindings(src):
        here = str(src.path)
        # Linked workers also compete with declarations elsewhere in the package.
        families = {name: p for name, p in src.templates
                    if name in src.dependency_routes or p in published(src).get(name, ())}
        calls = src.template_uses
        families.update(calls.keys())
        # A private expansion can select a different issuer from a public import.
        for (name, issuer), lines in calls.items():
            keep = name_owner(src, name, families[name])
            if issuer == keep:
                continue
            alias = private_name(src, name, issuer, keep, "template")
            for site in lines:
                targets[site][here, name] = alias
        return families

    def rename_type(src, name, origin, target, site):
        if isinstance(site, list):
            src.hidden_catalogs.setdefault(name, origin)
            if target and site == [origin, target]:
                src.private_codes[name, origin] = target
        here = str(src.path)
        if (here, name) in renamed:
            return
        if origin == here:
            if name in src.private_types:
                alias = fresh(reserved(src), name + "_type")
            elif target:
                alias = target  # Use the full name in place of the abbreviation.
            else:
                return
        else:
            if (here, name) not in type_uses():
                return
            alias = fresh(reserved(src), name + "_type")
            src.catalog_aliases[alias] = target or name, origin
        src.selected_types[alias] = name
        declared[src].add(alias)
        renamed[here, name] = alias

    for src in callers:
        here = str(src.path)
        local = dict(src.bindings["localTypes"])
        opened = {(kind, target): name for kind, name, target in src.bindings["selected"]}
        syntax = src.bindings["syntax"]
        types = {name: target for (k, target), name in opened.items() if k == "types"}
        workers = {(s["name"], s["declaration"]["file"]) for s in src.signatures if s["scope"] == "imported"}
        for (kind, _), name in opened.items():
            if kind == "calls" and name in types and (site := syntax.get(name)):
                rename_type(src, name, local.get(name, syntax_file(site)), types[name], site)
        root_workers = src.package_workers.keys()
        for name in sorted((root_workers | src.local_inputs) & syntax.keys()):
            site = syntax[name]
            if isinstance(site, str) and (file := syntax_file(site)) != here:
                rename_type(src, name, file, types.get(name), site)
        for name in sorted(src.private_types & (declared[src] | root_workers)):
            rename_type(src, name, here, None, syntax.get(name))
        for name, issuer in src.frame_issuers.items():
            if issuer == here:
                continue
            keep = name_owner(src, name, issuer)
            if issuer == keep:
                src.catalog_aliases[name] = name, issuer
            else:
                src.frame_aliases[name] = private_name(src, name, issuer, keep, "frame")
        if src.bindings["protocols"]:
            from .interfaces import protocol_sites
            own, protocols = protocol_sites(src)
            for name in sorted(own & syntax.keys()):
                site = syntax[name]
                origin = syntax_file(site)
                if origin and origin != here:
                    rename_type(src, name, origin, types.get(name), site)
                    applications.update((src.path, *src.position(pos)) for pos in protocols[name])
                    applications.update(src.authored(here, index, col) for index, (col, (key, _)) in src.trace("qualified_worker")
                                        if key.startswith(name + "_"))
        families = template_bindings(src)
        for name, family in families.items():
            site = syntax.get(name)
            if not site or published(src).get(name) != {family}:
                continue
            origin = local.get(name, syntax_file(site))
            if origin and origin != family:
                rename_type(src, name, origin, types.get(name), site)
                if family != here:
                    src.catalog_aliases[name] = name, family
        declarations = families | src.frame_issuers | dict.fromkeys(src.local_inputs, here)
        for name, worker in src.bindings["origins"]:
            site = syntax.get(name) or syntax.get(opened.get(("types", name)))
            # A grant can also have its own issuer, such as the Vector frame.
            uses = called.get((here, name))
            if worker == here or (name in root_workers and worker in src.sources):
                if name in src.local_exports and isinstance(site, str) and (file := syntax_file(site)) != here:
                    rename_type(src, name, file, types.get(name), site)
                if site or name not in declarations:
                    continue
            elif (name, worker) not in workers and not uses:
                continue
            if not site:
                origin = declarations.get(name)
            elif name in src.private_types:
                origin = here
            else:
                origin = local.get(name, syntax_file(site))
            if not origin or worker == origin:
                continue
            public = published(src).get(name, ())
            if not public and worker == src.package_workers.get(name):
                public = {worker}
            if worker in public and (origin in public or not site and len(public) > 1):
                # Keeping only the first import would silently remove a public declaration.
                src.review(0, f"rename the worker or the other public declaration named {name}")
                continue
            if not site:
                keep = name_owner(src, name, origin)
                if keep != here:
                    src.catalog_aliases[name] = name, keep
                if keep == worker and (worker == here or not uses or uses == {src}):
                    continue
            elif (origin == here and worker in public) or (name not in local and origin != here):
                if len(public) == 1 and origin not in public:
                    # The published spelling stays at its original issuer.
                    owner, = public
                    rename_type(src, name, origin, types.get(name), site)
                    issuer = name, owner
                elif (uses and not public and name not in src.catalog_aliases
                      and isinstance(site, str) and (here, name) not in type_uses()):
                    issuer = name, worker
                else:
                    issuer = src.catalog_aliases.get(name, (name, origin))
                if issuer[1] != here:
                    src.catalog_aliases[name] = issuer
                # An imported family can see a cast even if the caller reads
                # only the worker. Give such a call its own input.
                if issuer == (name, worker) and uses == {src}:
                    continue
            alias = opened.get(("calls", name))
            if not alias:
                if not uses:
                    continue
                alias = fresh(reserved(src), name + "_call")
            declared[src].add(alias)
            src.catalog_aliases[alias] = name, worker
            selected[here, name, False] = alias
    if renamed:
        _bind_roles(renamed, type_reads(), "choice_type", applications)
    return selected, renamed, targets


def _private_names(files, declared, conflicts):
    """Send each name back to the expansion that declared the worker."""
    closures, bound = defaultdict(set), []
    for src in files.values():
        for pos, w in src.trace("worker"):
            closures[w.site[0]].add(w.name)
            bound.append(((src, pos), (*w.site, w.name, False)))
    private = {}
    for src in files.values():
        own = private_workers(src, declared[src], closures[str(src.path)], conflicts[src])
        if own:
            private[src] = own
        if src.braced:
            # Value bodies are rebuilt from the checked tree, including their calls.
            src.value_workers = {name: alias for (name, closure), alias in own.items() if not closure}
    if not private:
        return private
    targets, local = {}, {}
    for src, names in private.items():
        for (name, closure), alias in names.items():
            (local if closure else targets)[str(src.path), name] = alias
    reads = []
    for src in files.values():
        for pos, file, i, name, prefix in _signature_sites(src):
            reads.append(((src, pos), (src.locate(file), i, name, bool(prefix))))
    _bind_roles(targets, reads, "worker")
    _bind_roles(local, bound, "worker")
    # A supplied name can also select the type, e.g. sizeof<symbol>().
    # Give that use a separate input before the worker argument changes.
    types = {(path, name): f"`{name}`" for (src, pos), (path, _, name, _) in bound
             if (path, name) in local and NAME.match(src.text, pos)[0].strip("`") != name}
    if types:
        _bind_roles(types, list(_type_reads(files)), "choice_type")
    return private


def _operations(src, selected, renamed, casts, conversions):
    """Keep each expression's worker or scalar conversion in its caller's scope."""
    operations = defaultdict(list)
    for (pos, site, name, body, _), (rows, aliases, quotes) in sorted(src.worker_uses.items()):
        if body in conversions:
            continue
        for callee, closure in sorted(aliases) or [(None, False)]:
            if (body, site, name) in casts:
                callee = renamed.get((src.locate(site[0]), name), name)
            elif selected:
                callee = selected.get((src.locate(site[0]), callee, closure), callee)
            for quote in sorted(quotes) or [False]:
                operations[pos, site, name, callee, closure, quote].append((body, rows))
    return operations


def _skipped_private(caller, names, operations):
    """Retain the worker visible inside a disabled arm, including a lexical closure."""
    reads = caller.trace("skipped_alias")
    if not reads:
        return
    path = str(caller.path)
    local = defaultdict(list)
    origins = caller.origins.get(path)
    limit = len(origins) if origins else caller.tokens[-1].line

    @cache
    def indent(i):
        # Closures can outlive the fragment that declared them. Reapply the
        # draft's column shifts to locate the binding in the expanded body.
        file, line, changes = origins[i - 1][:3] if origins else (None, i, ())
        src = caller.files.get(Path(file or path))
        if not src:
            return
        j = bisect_left(src.tokens, line, key=lambda t: t.line)
        if j == len(src.tokens) or src.tokens[j].line != line:
            return
        column = src.tokens[j].column
        for start, removed, inserted in reversed(changes):
            if column > start + removed:
                column += inserted - removed
        return column - caller.indents.get((path, i), 0)

    for src in caller.files.values():
        for _, worker in src.trace("worker"):
            file, start = worker.site
            if file == path and (worker.name, True) in names:
                column = indent(start)
                stop = next((i for i in range(start + 1, limit + 1)
                             if (c := indent(i)) is not None and c < column), limit + 1)
                local[worker.name].append(range(start + 1, stop))
    for i, (col, (name, rows)) in reads:
        body = caller.authored(path, i, col, dedented=False)
        closure = any(i in block for block in local[name])
        if alias := names.get((name, closure)):
            file, row, column = caller.authored(path, i, col, dedented=False, argument=True, single=True)
            if src := caller.files.get(file):
                key = src.offset(row, column), (path, i), name, alias, closure, False
                operations[src][key].append((body, rows))


def _selected_parameters(files, scopes, dynamic, reads):
    """A family can supply different binder names at one declaration."""
    borrowed = {}
    for caller in files.values():
        home = str(caller.path)
        local, aliases = None, {}
        for i, (file, line, _, _, env) in enumerate(caller.origins.get(home, ()), 1):
            site = f"{file or home}:{line}"
            if parameters := dynamic.get(site):
                local, aliases = scopes[site], {}
                for src, token, raw, alias in parameters:
                    name = expand_name(raw, env)[1]
                    reads.append(((src, token.start), (home, i, name, True)))
                    aliases[name] = alias
            if not aliases:
                continue
            # Expanded fragment rows can belong to a different file.
            calls = caller.invocations.get((home, i), ())
            if scopes.get(site) is local or any(scopes.get(f"{p}:{n}") is local for (p, n), _ in calls):
                borrowed.update(((home, i, name), alias) for name, alias in aliases.items())
    return borrowed


def _parameter_reads(files, scopes, dynamic, changes):
    reads = list(_type_reads(files))
    borrowed = _selected_parameters(files, scopes, dynamic, reads) if dynamic else {}
    for (src, pos), (file, i, name, bound) in reads:
        site = f"{src.path}:{src.position(pos)[0]}"
        if alias := scopes.get(site, {}).get(name):
            if alias == name:
                continue
            if (pos, (file, i), name) not in src.type_rows:
                changes[src, pos] = alias
                continue
        elif not bound:
            for (path, row), _ in src.invocations.get((file, i), ()):
                if alias := scopes.get(f"{path}:{row}", {}).get(name):
                    break
        if alias and alias != name:
            borrowed[file, i, name] = alias
    _bind_roles(borrowed, reads, "parameter_type")
    return borrowed


def _procedure_parameters(files, families):
    """Locate each checked binder, including declarations that emit no instruction."""
    headings = defaultdict(lambda: defaultdict(set))
    conflicts = set()
    for src in files.values():
        workers = {p["name"] for p in src.signatures}
        workers.update(n for kind, n, _ in src.bindings["selected"] if kind == "calls")
        for p in src.signatures:
            if p["scope"] != "local" or not p["type_params"]:
                continue
            d = p["declaration"]
            site = d["file"], d["line"]
            for i, name in enumerate(p["type_params"]):
                headings[site][i].add(name)
                if not p["public"] and name in workers:
                    conflicts.add((site, i))
    scopes, changes, dynamic = {}, {}, defaultdict(list)
    renamed = False
    for path in sorted({file for file, _ in headings}):
        if not (src := files.get(Path(path))):
            continue
        used = src.unquoted_names() | set(src.bindings["used"]) | src.selected_types.keys()
        for header, _, body in src.declarations({"fn", "proc"}):
            site = path, header[0].line
            if not (bound := headings.get(site)):
                continue
            location = f"{path}:{header[0].line}"
            family = families.get(location)
            supplied = family.bound if family else ()
            # A shared signature also binds parameters at this declaration.
            # Quote a literal if a template input would replace it.
            local = {n: f"`{n}`" if n in supplied else n for ns in bound.values() for n in ns}
            for i, (token, raw) in enumerate(parameter_tokens([t.text for t in header], header)):
                if (site, i) in conflicts:
                    alias = fresh(used, min(bound[i]) + "_type")
                    if len(bound[i]) > 1:
                        dynamic[location].append((src, token, raw, alias))
                        alias = None
                    else:
                        changes[src, token.start] = alias
                    local.update(dict.fromkeys(bound[i], alias))
                else:
                    for name in bound[i]:
                        if name != raw.strip("`") or raw in supplied:
                            local[name] = None  # Keep this name in its caller's scope.
            renamed |= any(alias and alias != n for n, alias in local.items())
            for row in (header, *body):
                scopes[f"{path}:{row[0].line}"] = local
    for src in files.values():
        src.parameter_scopes = scopes
    borrowed = _parameter_reads(files, scopes, dynamic, changes) if renamed or dynamic else {}
    for (src, pos), alias in changes.items():
        src.replace(*NAME.match(src.text, pos).span(), alias)
        src.input_patterns.add(pos)
    return changes, scopes, borrowed


def _worker_targets(files, local_names):
    """The issuing unit can bind a callback written in an imported declaration."""
    siblings, targets, conflicts = {}, {}, defaultdict(set)
    if not any(src.trace("signature_scope") or src.trace("callback_target") for src in files.values()):
        return siblings, targets, conflicts
    qualified = defaultdict(dict)
    callbacks = defaultdict(lambda: defaultdict(list))
    for src in files.values():
        operands = {(path, i): (NAME.match(src.text, pos), name.partition("<")[0].strip("`"))
                    for pos, (path, i, name) in src.trace("callback_target")}
        for pos, path, i, name, prefix in _signature_sites(src):
            line = src.position(pos)[0]
            if prefix:
                qualified[path][prefix + name, name] = f"{src.path}:{line}"
            if operand := operands.get((path, i)):
                arg, worker = operand
                callbacks[path][prefix + name, worker].append((src, line, arg, prefix, i))
    for caller in files.values():
        path = str(caller.path)
        direct = local_names[caller] | caller.bindings["typeHeads"].keys()
        direct.update(name for name, _ in caller.bindings["callees"])
        scoped = qualified[path]
        for (full, short), site in scoped.items():
            caller.namespace_labels.add(short)
            siblings[path, full, short] = site, short in direct
        if not (via := callbacks.get(path)):
            continue
        names = _authored_workers(caller)
        bindings = dict(caller.call_graph[0])
        for key, bound in caller.call_graph[1]:
            provider, worker = names.get(key, key), names.get(bound, bound)
            for src, line, arg, prefix, i in via.get((provider, worker), ()):
                issuer = path if bound in names else bindings[bound][0].rpartition(":")[0]
                supplied = caller != src and issuer != str(src.path)
                shadow = issuer in (path, str(src.path)) and (prefix + worker, worker) in scoped
                choices = targets.setdefault((src, line), (arg, {}))[1]
                choices[caller, worker, i] = shadow, supplied
                if shadow and bound in names:
                    conflicts[caller].add(worker)
    return siblings, targets, conflicts


def _bind_callbacks(targets, scopes, linked):
    """Omitted inputs keep lexical targets. Supply a caller-owned worker at its use."""
    def binding(src, worker, shadow=False):
        key = str(src.path), worker, False
        if shadow and key not in linked:
            # Select a public worker without changing its exported name.
            alias = fresh_alias(src, worker + "_file", src.catalog_aliases.keys() | src.namespace_labels)
            src.catalog_aliases[alias] = worker, str(src.path)
            linked[key] = alias
        return linked.get(key, worker)

    for (src, line), (arg, choices) in targets.items():
        raw = arg[0]
        scope = scopes.get(f"{src.path}:{line}")
        uses = []
        for (caller, worker, i), (shadow, supplied) in choices.items():
            moved = caller == src and raw != worker and binding(src, worker) != worker
            uses.append((caller, worker, i, shadow or moved, supplied))
        if not any(shadow or supplied for _, _, _, shadow, supplied in uses):
            if (value := binding(src, raw)) != raw:
                src.replace(*arg.span(), value)
            continue
        issued = defaultdict(list)
        if scope:
            for site, caller, args, _ in scope.instances:
                issued[caller, expand_name(raw, args)[1]].append(site)
                issued[caller, None].append(site)
        # A loop can bind several workers at one instantiation. Supply them
        # as columns, since its binder cannot name a family default.
        indexed = any((caller, worker) not in issued for caller, worker, _ in choices)
        inputs, roles = [], {}
        for caller, worker, i, shadow, supplied in uses:
            if scope:
                key = worker if indexed else raw
                if key not in roles:
                    roles[key] = fresh_alias(src, worker + "_callback", scope.inputs)
                overrides = {}
                if supplied or caller == src and shadow and key != worker:
                    sites = issued[caller, None if indexed else worker]
                    overrides = dict.fromkeys(sites, binding(caller, worker, shadow))
                value = scope.member(roles[key], binding(src, key), overrides)
            else:
                value = binding(caller, worker, shadow)
            inputs.append((src, (str(caller.path), i), (), value))
        if len({v for _, _, _, v in inputs}) > 1:
            src.bound_names[arg.span()] = [("worker", inputs)]
        elif value != raw:
            src.replace(*arg.span(), value)


def _value_operations(files, scopes, pending, declared, siblings):
    """Route a checked worker back to its written operand or implicit argument."""
    choices = defaultdict(set)
    supplied = defaultdict(lambda: defaultdict(set))
    fallbacks, forced = {}, set()
    defaults = {(src, src.offset(line, col)): name for src in files.values()
                for line, (name, (_, sites)) in src.trace("template_default") for col, _ in sites}
    actuals = {src: dict(src.trace("template_actuals")) for src in files.values()}
    workers = {(scopes.get(site), name) for (_, site), name, _ in worker_sites(files)}
    original, spelling = {}, {}

    def selector(scope, name, closure, implicit=False):
        # A closure may rebind a worker midway through a fragment. The
        # earlier reference has to keep its own lexical choice.
        key = scope, name
        # A draft implicit worker could bypass a same-named input on
        # a fragment relaying that call. Keep both bindings available.
        hidden = implicit and name in scope.bound and name not in scope.declared
        if not hidden and (closure or key not in workers):
            return name
        if key not in original:
            names = all_spellings(files.values())
            role = fresh(names | scope.inputs, name + "_worker")
            original[key] = role
            spelling[scope, role] = name
            scope.share({role})
        return original[key]

    def issued_calls(origin, operations):
        # Siblings in one family can keep a short spelling across instantiations.
        # A competing declaration requires the full worker in each emitted row.
        reads, explicit = defaultdict(list), set()
        for pos, source, name, callee, closure, quote in operations:
            site, shadow = siblings.get((origin.locate(source[0]), callee, name), (None, False))
            if not closure and site in scopes:
                here = f"{origin.path}:{origin.position(pos)[0]}"
                if scopes.get(here) is scopes[site]:
                    if shadow:
                        explicit.add(pos)
                    else:
                        callee = name
            reads[pos].append((pos, source, name, callee, closure, quote))
        for pos, uses in reads.items():
            if pos in explicit:
                inputs = [(origin, site, (), _worker_name(name, worker or name, True, quote))
                          for _, site, name, worker, _, quote in uses]
                origin.bound_names[NAME.match(origin.text, pos).span()] = [("worker", inputs)]
            else:
                yield from uses


    for origin, operations in pending.items():
        if siblings and scopes:
            operations = list(issued_calls(origin, operations))
        workers_at = defaultdict(set)
        for pos, _, name, callee, closure, _ in operations:
            workers_at[pos, name].add(callee if closure or _needs_full_name(origin, name, callee, declared) else name)
        for pos, source, name, callee, closure, quote in operations:
            varying = len(workers_at[pos, name]) > 1
            if (not closure and callee != name and callee in declared[origin]
                    and (not varying or ["calls", name, callee] in origin.bindings["selected"])):
                fallbacks[origin, name] = callee
                if (origin, pos) in defaults:
                    # The default itself still names the provider's worker.
                    choices[origin, pos, name].add((source, callee))
            follows = varying or closure or (callee and callee not in declared[origin])
            src, role = origin, name
            line = f"{src.path}:{src.position(pos)[0]}"
            # Follow a selector to the argument that supplied its spelling.
            site = None
            callers = iter(origin.enclosing(source, pos))
            for (file, row), bindings in callers:
                scope = scopes.get(line)
                caller = f"{file}:{row}"
                # A selected worker belongs to its row even if another call
                # captures the same spelling as a separate template input.
                if pos in src.row_workers or not scope:
                    break
                if caller not in scope.callers:
                    if (src, pos) in defaults:
                        continue
                    break
                if closure and callee in scope.declared and callee != name:
                    break
                args = dict(bindings)
                # One literal can name a different worker in each namespace.
                implicit = varying and name not in args.values()
                if implicit and name not in scope.inputs:
                    workers.add((scope, name))
                role = selector(scope, name, closure, implicit)
                if role in scope.inputs and role in scope.syntax:
                    site = caller
                    if role != name:
                        choices[src, pos, name].add((source, role))
                    break
                if name not in args.values():
                    break
                key, _, _ = _selector_input(src, pos, args, name, set())
                provider = files[Path(file)]
                given = dict(actuals[provider][row])
                key = defaults.get((src, pos), key)
                col, default = given.get(key, (None, ""))
                if not col:
                    if default == name and follows:
                        role, site = key, caller
                        forced.add((scope, role))
                    break
                at = provider.offset(row, col)
                if key == name and provider.text.startswith("..", at):
                    site = caller
                    break
                src, pos, line = provider, at, caller

            # Each implicit link needs its own argument if another
            # expansion supplies a different worker to the same fragment.
            if site:
                for (file, row), _ in callers:
                    parent = scopes.get(site)
                    caller = f"{file}:{row}"
                    if not parent or caller not in parent.callers:
                        break
                    if closure and callee in parent.declared and callee != name:
                        break
                    # A sibling stops the relay. Binding its short name to a
                    # qualified worker here would also rename the heading.
                    sibling, shadow = siblings.get((origin.locate(source[0]), callee, name), (None, False))
                    if not closure and scopes.get(sibling) is parent:
                        if not shadow:
                            callee = name
                            break
                        workers.add((parent, name))
                    forwarded = selector(parent, name, closure, implicit=follows)
                    if follows and forwarded not in parent.bound:
                        parent.share({forwarded})
                    if forwarded not in parent.inputs or forwarded not in parent.syntax:
                        break
                    supplied[scopes[line], role][site].add(forwarded)
                    role, line, site = forwarded, site, caller
            home = files[Path(site.rpartition(":")[0])] if site else src
            if pos in src.row_workers:
                home = files[src.path_for(source[0])]
            target = _worker_name(name, callee, closure or _needs_full_name(home, name, callee, declared), quote)
            if site:
                supplied[scopes[line], role][site].add(target)
            else:
                choices[src, pos, name].add((source, target))

    for (src, pos, name), uses in choices.items():
        if any(target != name for _, target in uses):
            src.value_calls.extend((pos, source, name, target) for source, target in sorted(uses))
    providers = {scope: path.rpartition(":")[0] for path, scope in scopes.items()}
    for (scope, role), sites in supplied.items():
        if (scope, role) not in forced and all(targets == {role} for targets in sites.values()):
            continue
        src = files[Path(providers[scope])]
        name = spelling.get((scope, role), role)
        for site, targets in sites.items():
            if len(targets) > 1:
                file, _, line = site.rpartition(":")
                caller = files[Path(file)]
                caller.review(caller.offset(int(line)),
                              f"Pass a worker for each use of {name} ({', '.join(sorted(targets))}).")
            else:
                scope.member(role, fallbacks.get((src, name), name), {site: targets.pop()})


def _worker_parameters(src, row, labels):
    from .calls import call_arguments

    names = [name for _, name in parameter_tokens(labels, row)]
    if "(" in labels:
        for cells in call_arguments(row, labels.index("("))[0]:
            colon = next((i for i, t in enumerate(cells) if t.text in (":", "=")), len(cells))
            names.extend(k for _, k in _name_tokens(src, cells[:colon]))
    return names


def unobserved_rows(src):
    """Yield lexical inputs in unused templates and skipped workers."""
    from .template_inputs import _header

    unseen = {line for line in src.trace("template_headers") if not src.template_calls.get((src.path, line))}
    skipped = {line: col for line, (_, col) in src.trace("inactive_fn")}
    if skipped:
        for pos, _ in src.trace("signatures"):
            skipped.pop(src.position(pos)[0], None)
    if not unseen and not skipped:
        return
    src.lexical_codes = columns.lexical_catalogs(src)
    loops = {src.tokens[form["head"]].line: form for form in src.selectors}
    scope = []
    for line, row in src.rows.items():
        indent = row[0].column
        if line in skipped:
            # Header dimensions use the catalog even if a parameter shadows it.
            header, defaults = line, {}
            col = skipped[line]
            head = [t for t in row if t.column < col] if col else row
            bindings = dict.fromkeys(_worker_parameters(src, head, [t.text for t in head]))
            yield line, head, {}
            if body := row[len(head) + 1:]:
                yield line, body, bindings
            scope = [(indent, bindings, False)]
            continue
        if line in unseen:
            header = line
            _, head, first, fields, _ = _header(src, row)
            end = len(head) - templates.parenthesized(head, first)
            starts = [head.index(token) for token in fields.values()] + [end]
            bindings, defaults = {}, {}
            for key, (start, stop) in zip(fields, pairwise(starts)):
                args = head[start:stop]
                if args[-1].text == ",":
                    args = args[:-1]
                rhs = next((t.end for t in args if t.text == "="), None)
                value = src.text[rhs:args[-1].end].strip() if rhs is not None else None
                if value and ("." in value or "[" in value):
                    defaults[key] = [t for t in args if t.start >= rhs]
                if value and NAME.fullmatch(value):
                    _, value = expand_name(value, {n: v or "?" for n, v in bindings.items()})
                    if "?" in value:
                        value = None
                bindings[key] = value
            bindings.update(dict.fromkeys(k for _, k in _name_tokens(src, row[len(head) + 1:])))
            scope = [(indent, bindings, False)]
            continue
        while scope and indent <= scope[-1][0]:
            scope.pop()
        if not scope:
            continue
        _, bindings, _ = scope[-1]
        labels = [t.text for t in row]
        nested = []
        stem = labels[int(labels[0] in ("pub", "policy", "private")):]
        if stem and stem[0] in ("fn", "proc"):
            nested = _worker_parameters(src, row, labels)
            bindings = bindings | dict.fromkeys(nested)
        if defaults:
            for token, spelling in _name_tokens(src, row):
                key = spelling.strip("{}`")
                if key in defaults and bindings.get(key) and not columns.call_target(
                        src, row, token.start, token.start + len(spelling)):
                    yield header, defaults.pop(key), bindings
        yield header, row, bindings
        loop = src.static_scopes.get(f"{src.path}:{line}")
        if loop:
            nested = loop[2]
        local = []
        if nested:
            resolved = dict.fromkeys(nested)
            if loop:
                values = {k: v or "?" for k, v in bindings.items()}
                cells = columns.source_rows(src, loops[line], values)
                for key in loops[line]["fields"]:
                    names = {expand_name(r[key], values)[1] for r in cells}
                    if len(names) == 1:
                        resolved[key] = names.pop()
            bindings = bindings | resolved
        elif ":=" in labels or labels[0] in ("let", "using", "place"):
            first = int(labels[0] in ("static", "let", "using", "place"))
            end = next((i for i, t in enumerate(row) if t.text in (":=", "=", ":")), len(row))
            local = [k for _, k in _name_tokens(src, row[first:end])]
            if labels[0] == "let" and len(local) == 1 and labels.count("=") == 1:
                assignments.initialize(src, row, labels.index("="))
        elif stem and (stem[0] in ("record", "type", "codes") or stem[:2] in (["static", "codes"], ["static", "table"])):
            at = len(labels) - len(stem) + (2 if stem[0] == "static" else 1)
            local = [k for _, k in _name_tokens(src, row[at:at + 1])]
        if local:
            # A static expansion adds declarations to its surrounding scope.
            for j in reversed(range(len(scope))):
                margin, outer, expand = scope[j]
                scope[j] = margin, outer | dict.fromkeys(local), expand
                if not expand:
                    break
            bindings = scope[-1][1]
        scope.append((indent, bindings, labels[:2] == ["static", "expand"]))


def _column_workers(src, owner, exposed, protect):
    """A worker binds the protected spelling. A bare read can still select the column."""
    labels = defaultdict(set)
    shadowed = set()
    for pos, (_, (rows, name)) in src.trace("worker_label"):
        labels[pos].add(name)
        if any(key.strip("{}") == name for _, (_, row) in rows for key, _ in row):
            shadowed.add(pos)
    dynamic = {}
    for pos in sorted(shadowed):
        home = owner.get(f"{src.path}:{src.position(pos)[0]}")
        if home not in exposed:
            continue
        t = src.token_at(pos)
        if labels[pos] == {t.text}:
            src.replace(pos, t.end, "{" + protect(home, t.text) + "}")
        elif t.text in home.bound:
            src.caller_labels.add(pos)
            dynamic[pos] = NAME.match(src.text, pos)
        else:
            continue
        src.input_patterns.add(pos)
    if dynamic:
        calls = defaultdict(list)
        for pos, (site, reading) in src.trace("worker_label"):
            if pos in dynamic:
                calls[pos, tuple(site)].append(reading)
        for (pos, site), readings in calls.items():
            # A label fixed throughout the range needs just one argument.
            if len(names := {name for _, name in readings}) == 1:
                readings = [([], names.pop())]
            for rows, name in readings:
                src.protected_labels.append((dynamic[pos], site, rows, True, f"`{name}`"))
    return labels


def _inherited_columns(src, owner, exposed, protected):
    """Give each selected contract the same scope as its forwarded places."""
    contracts = defaultdict(set)
    workers = defaultdict(set)
    active = set()
    signatures = _selected_contracts(src)
    for pos, (site, (name, (_, field))) in src.trace("worker_open"):
        home = owner.get(f"{src.path}:{src.position(pos)[0]}")
        if home in exposed and (pos, name) in signatures:
            contracts[home, pos].add(name)
            if field in protected:
                workers[tuple(site)].add(field)
                active.add((home, pos))
    if not active:
        return {}
    # Another signature at this site can omit the role and use the caller.
    for home, pos in active:
        home.share(contracts[home, pos])
    selected = {line: set().union(*(workers[w] for w in sites if w in workers))
                for line, sites in src.worker_roles.grants.items()}
    # A template argument still reads the selected column inside the worker.
    for line, args in src.trace("template_actuals"):
        if names := selected.get(line):
            for key, (col, _) in args:
                if col is None:
                    continue
                t = src.token_at(src.offset(line, col))
                if t.text in names:
                    src.replace(t.start, t.end, "{" + t.text + "}")
                elif t.text == ".." and key in names:
                    src.worker_roles.forwarded[line][key] = "{" + key + "}"
    return {f"{src.path}:{line}": names for line, names in selected.items() if names}


def _column_inputs(files, owner, row_names, row_inputs, ranges):
    """Keep the selected column and the forwarded place visible to nested workers."""
    local_rows, protected, inherited = defaultdict(set), {}, {}
    if not ranges:
        return local_rows, protected, inherited
    used = all_spellings(files.values()) | set(row_names.values()) | set(row_inputs.values())
    exposed = set()

    def protect(home, key):
        if key not in protected:
            protected[key] = fresh(used, "forwarded_" + key)
        alias = protected[key]
        home.share({alias})
        exposed.add(home)
        return alias

    # A caller can exchange the value and position labels. Keep the
    # same spelling for all their bindings in the declaring fragment.
    supplied = set()
    for head, key in ranges:
        site = f"{head[0]}:{head[1]}"
        outer = owner.get(site)
        if outer and (scope := files[head[0]].static_scopes.get(site)):
            labels = scope[2]
            if key not in labels or (key not in outer.bound and outer.bound.intersection(labels)):
                supplied.add((outer, key))
    for (head, key), reads in ranges.items():
        outer = owner.get(f"{head[0]}:{head[1]}")
        if (outer, key) not in supplied:
            continue
        outer.share({key})
        exposed.add(outer)
        del row_names[head, key]
        for src, at, name in reads:
            home = owner.get(f"{src.path}:{src.position(at)[0]}")
            if home:
                home.share({key})
            place = protect(home, key) if home else f"`{key}`"
            src.protected_inputs[at, name][key] = place

    for src in files.values():
        worker_labels = _column_workers(src, owner, exposed, protect)
        inherited.update(_inherited_columns(src, owner, exposed, protected))
        cells = set(src.trace("worker_cell"))
        for at, (head, (keys, term)) in src.trace("range_columns"):
            if term == "..":
                continue
            site = f"{src.path}:{src.position(at)[0]}"
            home = owner.get(site)
            declaring = owner.get(f"{head[0]}:{head[1]}")
            if home in exposed:
                if (protected.get(term) in home.inputs and (at, term) in cells
                        and term not in inherited.get(site, ()) and src.token_at(at).text == term):
                    src.input_patterns.add(at)
                names = {key.strip("{}") for key in keys if term in (key, "{" + key + "}")}
                if home is declaring:
                    home.syntax.update(names)
                else:
                    home.share(names)
                    if declaring:
                        declaring.share(names)
            if home and home is not declaring:
                bindings = {key for key in keys if (head, key) in row_names}
                for key in bindings:
                    src.column_reads[at, key] = row_inputs[key]
                    home.share({row_inputs[key]})
                if declaring and bindings:
                    local_rows[declaring].update(bindings)
                    declaring.syntax.update(worker_labels[at])
    return local_rows, protected, inherited


def rewrite(files, sdk=()):
    from . import builtins
    from .calls import WorkerBindings

    row_names, row_inputs, ranges = forwarding.implicit_columns(files)
    fragments = defaultdict(Fragment)
    calls = defaultdict(set)
    for src in files.values():
        src.template_calls = calls
        src.required_sdk_blocks = set()
        src.selector_inputs, src.varying_selectors = substitutions.selectors(src)
        src.forwarded_columns = row_names
        src.column_reads = {}
        src.protected_labels = []
        src.protected_inputs = defaultdict(dict)
        src.template_binders = set()
        src.namespace_labels = set()
        src.static_scopes = {}
        for loop in src.selectors:
            head, last = src.tokens[loop["head"]], src.tokens[loop["stop"] - 1]
            # Keep the ordinal and joined labels such as {root}eft.
            labels = src.tokens[loop["head"] + 2:loop["selector"] - 1]
            names = [n for _, n in _name_tokens(src, labels)]
            src.static_scopes[f"{src.path}:{head.line}"] = head, last, names
        src.forwarded_holes = defaultdict(set)
        src.observed_rows = columns.observed_rows(src)
        src.row_workers = columns.selected_workers(src)
        src.exposed_inputs = set()
        src.linked_binders = _linked_reads(src)
        actuals = dict(src.trace("template_actuals"))
        # An SDK family can expand a fragment supplied by the caller.
        # Observe its body without adding the SDK call to the editable sites.
        for line, bindings in src.trace("external_expansion"):
            f = fragments[f"{src.path}:{line}"]
            f.bound.update(name for name, _ in bindings)
            f.rebound.update(name for name, value in bindings if value != name)
        uses = chain(src.trace("fragment_use"), src.trace("family_use"))
        for call, (provider, (line, bindings)) in uses:
            path = src.path_for(provider)
            arguments = dict(bindings)
            calls[path, line].add(((src.path, call), tuple(sorted(arguments.items()))))
            if path not in files:
                continue
            f = fragments[f"{path}:{line}"]
            site = f"{src.path}:{call}"
            f.callers.add(site)
            defaults = {key for key, (col, _) in actuals.get(call, ()) if col is None}
            f.instances.append((site, src, arguments, defaults))
            for name, value in bindings:
                if value.startswith("{") and value.endswith("}"):
                    src.forwarded_holes[value].add(call)
                f.bound.add(name)
                if value != name or name in defaults:
                    f.rebound.add(name)
    for src in files.values():
        src.lexical_rows = list(lexical_rows(src, unobserved_rows(src)))
    local_names = {src: {s["name"] for s in src.signatures if s["scope"] == "local"} for src in files.values()}
    # A successful worker lookup can precede a scalar cast. Keep the
    # evaluator's choice at each expansion of the same written operand.
    casts = {((src.path, *src.position(pos)), site, value.partition("<")[0])
             for src in files.values() for pos, (site, value) in src.trace("cast_read")}
    linked, renamed, targets = _linked_names(files, local_names, casts)
    siblings, callbacks, conflicts = _worker_targets(files, local_names)
    private = _private_names(files, local_names, conflicts)
    receiver_roles(files, private, renamed)
    for src, own in private.items():
        linked.update(((str(src.path), *key), target) for key, target in own.items())
    _bind_frames(files)

    def worker_operations(families):
        edits, scopes, borrowed = _procedure_parameters(files, families)
        conversions = {site for src in files.values() for site in builtins.conversions(src, linked, borrowed)}
        operations = {src: _operations(src, linked, renamed, casts, conversions) for src in files.values()}
        for src, names in private.items():
            _skipped_private(src, names, operations)
        return operations, edits, scopes

    if not (targets or fragments or sdk or any(
            src.selectors or src.hidden_catalogs or src.trace("row_collection") for src in files.values())):
        operations, _, _ = worker_operations({})
        _bind_callbacks(callbacks, {}, linked)
        _value_operations(files, {}, operations, local_names, siblings)
        return WorkerBindings(files, {})

    rows, owner, families, words, gaps = {}, {}, {}, {}, {}
    forwarded = defaultdict(set)
    braces, headers = {}, []
    for src in files.values():
        for _, part in storage_parts(src, labels=True):
            src.member_labels.update(t.start for t in part)
        # A joined operand captures one place, even when its parts also name locals.
        storage = {t.start: name.partition(".")[0] if not i else ""
                   for name, part in storage_parts(src) for i, t in enumerate(part)}
        active = None
        selected_headers = defaultdict(list)
        for (line, _), (_, (bindings, _)) in src.trace("selector_rows"):
            selected_headers[line].append(dict(bindings))
        for line, row in src.rows.items():
            site = f"{src.path}:{line}"
            rows[site] = src, row
            if active and row[0].column > margin:
                src.template_lines[line] = header
                labels = [t.text for t in row]
                words[site] = {storage.get(t.start, t.text) for i, t in enumerate(row)
                               if t.start not in src.member_labels and (not i or labels[i-1] != ".")
                               and not substitutions.braced_input(row, i, active.bound)}
                if labels[:2] == ["codes", ":"]:
                    active.code_selectors.update(n for _, n in _name_tokens(src, row) if "{" in n)
                if family:
                    families[site] = active
                    if row[0].column <= level:
                        parameters = []
                    if declared := list(parameter_tokens(labels, row)):
                        level, parameters = row[0].column, declared
                        terms = []
                        headers.append((src, active, declared, terms))
                        for t, _ in declared:
                            braces[src, t.start] = active, t, None
                    if parameters:
                        terms.extend(_name_tokens(src, row))
                    continue
                owner[site] = active
                active.written.update(labels)
                _selected_binders(src, active, row, labels, selected_headers[line], body)
                if "static" in labels:
                    active.indices.update(k for left, k, right in zip(labels, labels[1:], labels[2:])
                                          if left in ("[", "@") and right == "]")
                editor = labels[0] == "edit" and "->" in labels
                if len(labels) == 2 and labels[1] == ":":
                    active.labels[labels[0]] = row[0]
                elif (":=" in labels and labels[0] != "static") or labels[0] == "let" or editor:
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
                body = range(line + 1, substitutions.scope_end(src, row, margin + 1).line + 1)
                level, parameters = margin, []
                family = any(t.text == "family" for t in row[:2])
                begin = next((i+1 for i, t in enumerate(row) if t.text == "="), len(row))
                active.default_names = {t.text for i, t in enumerate(row[begin:], begin)
                                        if not substitutions.braced_input(row, i, active.bound)}
                if begin < len(row):
                    active.default_sources = _default_sources(src, row)
                for value in src.qualified_defaults.get(line, {}).values():
                    active.default_names.update(re.findall(r"\w+", value))
            else:
                active = None
                if row[0].text == "static" and site not in src.static_scopes:
                    _selected_binders(src, None, row, [t.text for t in row], selected_headers[line])
        for line, col, _, prefix, tail in templates.forwarded_ranges(src):
            site = f"{src.path}:{line}"
            gaps[site] = col, bool(tail)
            if site in owner:
                words[site].update(prefix + tail)
        for (line, _), (_, (_, (member, (take, value)))) in src.trace("inner_operand"):
            # A draft row in an enclosing expansion can name a
            # caller's place without spelling it inside the helper.
            if not member and take is not None:
                forwarded[f"{src.path}:{line}"].add(value)
        for pos, (_, names) in src.trace("expanded_roles"):
            forwarded[f"{src.path}:{src.position(pos)[0]}"].update(names)
        for line, names in src.worker_roles.fallback.items():
            forwarded[f"{src.path}:{line}"].update(names)

    skipped = defaultdict(set)
    for src in files.values():
        for index, (col, (_, (_, selected))) in src.trace("skipped_member"):
            path, line, _ = src.authored(str(src.path), index, col, dedented=False)
            site = f"{path}:{line}"
            if f := owner.get(site):
                skipped[f].update(value for _, (_, cells) in selected
                                  for key, value in cells if key in words[site])
        for _, row in src.skipped_calls:
            site = f"{src.path}:{row[0].line}"
            if f := owner.get(site):
                skipped[f].update(t.text for before, t in pairwise(row)
                                  if before.text in ("(", ",") and t.text in words[site])

    operations, bound_types, parameter_scopes = worker_operations(families)
    for declaration in headers:
        _capture_parameters(*declaration, braces)
    facts = _owners(files, owner, words, rows, fragments)
    cells = {f"{src.path}:{src.position(at)[0]}" for src in files.values() for at, _ in src.trace("worker_cell")}
    borrowed, replaced = defaultdict(set), defaultdict(set)
    declarations = {key: (name, owner.get(key[1]), formals)
                    for key, name, formals in worker_sites(files)}
    opened = defaultdict(set)
    for src in files.values():
        fields = defaultdict(set)
        for _, (head, (_, (slot, field))) in src.trace("worker_open"):
            if slot != field:
                fields[tuple(head)].add((slot, field))
        for pos, worker in src.trace("worker"):
            opened[worker.target, f"{src.path}:{src.position(pos)[0]}"].update(fields[worker.site])
    foreign = defaultdict(set)
    workers = WorkerBindings(files, families)
    origins = workers.origins
    scopes = owner | families
    for src in files.values():
        groups = {slot: path[0] for paths in src.trace("group_paths") for slot, path in paths}
        # Package calls can still name the source worker after its
        # declaration acquired a private, file-qualified procedure name.
        aliases = {(p["origin"], name): binding for p in src.procedures
                   if (binding := declarations.get((p["sourceName"], p["location"])))
                   for name in (p["name"], p["sourceName"])}
        # A named package module lowers local calls to generated procedure names.
        unit = getattr(src, "module_prefix", "")
        authored = _authored_workers(src) if unit else {}
        for proc in src.procedures:
            fields = opened.get((proc["sourceName"], proc["location"]), ())
            _, home, formals = aliases.get((proc["origin"], proc["name"]), (None, None, ()))
            slots, labels = _frame(proc, facts)
            for op in proc["body"]:
                site = op["location"]
                fragment = owner.get(site)
                used = operands(op)
                if home:
                    # A supplied block or static cell can reach a worker
                    # slot even through another closure or a packed field.
                    roots = {arg.partition(".")[0] for arg in used}
                    for key in roots.intersection(formals):
                        name = groups.get(key, key)
                        if fragment is home and site not in cells:
                            replaced[home, name].update(t.text for t in rows[site][1] if t.text in home.bound)
                        else:
                            borrowed[home].add(name)
                outer = _observe_slots(op, used, fragment, words.get(site, ()), slots, labels)
                called = set()
                # A grant of an opened field reads through its record slot.
                # Only a different fragment needs to receive that field.
                if op["words"][0] == "read.place" and tuple(op["words"][2:]) in fields:
                    field = op["words"][-1]
                    if fragment is not home:
                        outer.add(field)
                        called.add(field)
                    elif home and field in forwarded[site]:
                        home.syntax.add(field)
                for target in op["targets"]:
                    if worker := aliases.get((proc["origin"], target)):
                        name, declaring, _ = worker
                        if declaring is not fragment:
                            called.add(name)
                            if declaring:
                                declaring.share_local(name)
                if (fragment or site in families) and (provider := rows[site][0]) is not src:
                    for target in op["targets"]:
                        name = authored.get(target, target)
                        family = None if fragment else families[site]
                        if workers.from_caller(src, provider, family, name, target):
                            if fragment:
                                called.add(name)
                            else:
                                foreign[src].add((site, name))
                if fragment:
                    # Include a plain argument from a skipped call when the
                    # enclosing procedure supplies that slot to the fragment.
                    if fragment in skipped:
                        free = {n for n in skipped[fragment] & slots.keys() if slots[n][0] is not fragment}
                        fragment.observe(free, set(), free, set())
                    if fragment is home:
                        # A selected row can supply the name of a worker formal.
                        # Forward its spelling so an inner operand can bind to it.
                        fragment.syntax.update(outer.intersection(formals, forwarded[site]))
                        outer.difference_update(formals)
                    elif home:
                        called.update(outer.intersection(formals))
                    called.update(groups[n] for n in outer & groups.keys())
                    # A worker-local declaration does not bind an outer frame's slots.
                    if fragment is not home:
                        fragment.bound.difference_update(fragment.declared.keys() & (outer | called) & words[site])
                    # A selected index reads a caller slot on an expanded body row.
                    fragment.observe(outer, called, words[site] | (fragment.indices & outer), forwarded[site])

    _selected_places(files, owner)

    local_rows, protected, inherited = _column_inputs(files, owner, row_names, row_inputs, ranges)
    for src in files.values():
        for selector in src.column_inputs:
            token = src.tokens[selector["selector"]]
            site = f"{src.path}:{token.line}"
            fragment = owner.get(site)
            if fragment:
                # The labels before 'in' bind names. Only the selector
                # can read a caller's worker or place.
                members = src.tokens[selector["selector"]:selector["first"]]
                names = (set(chain.from_iterable(selector["rows"])) if selector["rows"] else
                         words[site].intersection(t.text for t in members))
                fragment.worker_rows.append((names, src, token.start, selector["rows"]))
        _member_defaults(src, fragments, scopes)
    # A projected selector forwarded by several fragments can originate in
    # a parameter default on the first fragment's header.
    defaults = {site: f.default_names for site, f in fragments.items()}
    templates_by_site = fragments | scopes
    capture = _captured_name(templates_by_site, rows)
    catalogs = _row_selections(files, templates_by_site, rows)
    selections = _syntax_reads(files, templates_by_site, defaults | words, rows, families,
                               braces, capture, catalogs)
    for src in files.values():
        for pos, (site, name) in src.trace("member_shadows"):
            line, _ = src.position(pos)
            authored = f"{src.path}:{line}"
            header = fragments.get(authored)
            path, body_line, _ = src.authored(*site, 1)
            body_site = f"{path}:{body_line}"
            # A generated worker reads its own parameter when a family
            # default supplies the parameter name and the read.
            if (header and families.get(body_site) is not header and
                    name in header.default_names and pos not in src.member_defaults):
                root = header.composed.get(name, name)
                header.share({root})
                if root != name:
                    header.literal_reads.add((authored, name))
            # A token in a grouped argument or default can refer to a
            # local that the fragment creates before evaluating the input.
            body = owner.get(body_site)
            if body and (path, body_line) != (src.path, line):
                body.share_local(name)
            if body and name in body.slots and (fragment := owner.get(authored)):
                term = NAME.match(src.text, pos)
                if term and term[0].startswith("{"):
                    _share_place_prefix(src, fragment, pos, site, name)
                elif term and "{" in term[0]:
                    caller = files[src.path_for(site[0])]
                    stack = caller.invocations[tuple(site)]
                    uses = [(route, dict(stack[-len(route)][1]))
                            for route, _ in _expanded_uses(caller, site[1], fragment)]
                    selections[caller].append((authored, pos, name, False, uses))
        # A worker may be nested in another worker's compact block.
        nested = {(src.position(pos)[0], w.name) for pos, w in src.trace("worker")}
        for pos, (path, _), name, target, closure, _ in operations[src]:
            # An ordinary provider call keeps its declaring scope.
            if not closure and (not target or path == str(src.path) or name == target):
                continue
            site = f"{src.path}:{src.position(pos)[0]}"
            if template := scopes.get(site):
                # A namespace qualifies siblings that the family already declares.
                if not closure and workers.generated.get((src, target)) is template:
                    continue
                if closure and (target in template.declared or (src.position(pos)[0], target) in nested):
                    continue
                template.syntax.add(name)
                if name in words[site]:
                    template.share({name})
        for pos, (_, (path, name, declaration, _)) in src.trace("signature_read"):
            line, _ = src.position(pos)
            site = f"{src.path}:{line}"
            template = scopes.get(site)
            if not template or name not in words[site] or NAME.match(src.text, pos).span() in src.bound_names:
                continue
            # Local contracts retain their declaration site. Imported groups
            # come from the file in which the draft expanded the template.
            if _caller_group(src, line, path, declaration):
                template.share({name})
    _lexical_workers(files, scopes, operations, local_names, origins, owner, selections)
    _skipped_workers(workers, selections)
    labels = _shared_worker_labels(files, templates_by_site, borrowed, replaced)
    prefixes = _selected_names(foreign, selections, templates_by_site, rows, braces, capture, labels)
    _locals(files, fragments, owner, rows)
    # A draft default could read a place from the caller, bypassing
    # even a same-named argument on the surrounding fragment.
    defaults = defaultdict(lambda: defaultdict(set))
    for src in files.values():
        for line, arguments in src.trace("template_actuals"):
            for key, (column, value) in arguments:
                if column is None:
                    defaults[f"{src.path}:{line}"][key].add(value)

    def places(fragment, site):
        for key, values in defaults.get(site, {}).items():
            earlier, _ = fragment.default_sources.get(key, (None, None))
            if not earlier and key in fragment.bound and key not in fragment.conflicts and len(values) == 1:
                value, = values
                if value in fragment.slots:
                    yield key, value

    @cache
    def selected_rows(site):
        src, row = rows[site]
        return {row_inputs[key]: alias
                for first, last, keys in src.static_scopes.values() if first.line < row[0].line <= last.line
                for key in keys if (alias := row_names.get(((src.path, first.line, first.column), key)))}

    # A nested call also needs any caller bindings forwarded implicitly.
    worker_formals = defaultdict(set)
    for _, home, formals in declarations.values():
        worker_formals[home].update(formals)
    pending = [*fragments.values(), *sdk]
    while pending:
        inner = pending.pop()
        inner.syntax.update(inner.inputs & worker_formals[inner])
        # A saved column reads the spelling of a place before its loop.
        inner.syntax.update(inner.slots & inner.column_names.keys())
        # A static cell can supply a caller's worker several expansions later.
        for names, src, pos, table in inner.worker_rows:
            if exposed := (inner.syntax | inner.slots) & names:
                inner.share(exposed)
                if table:
                    src.static_lists[pos] = table
        required = inner.inputs - inner.fallbacks.keys()
        for site in inner.callers:
            if family := families.get(site):
                local = {name for name, bound in parameter_scopes.get(site, {}).items() if bound}
                if family.observe(set(), inner.syntax - local, words[site], required):
                    pending.append(family)
            if outer := owner.get(site):
                needed = required.difference(selected_rows(site)) if row_names else required
                supplied = forwarded[site] | needed | {name for _, name in places(inner, site)}
                if outer.observe(inner.slots, inner.syntax, words[site], supplied):
                    pending.append(outer)
    # A selected row can call a different worker without changing its spelling.
    for src in files.values():
        for t, (_, (env, (selected, _))) in src.observed_rows:
            fragment = owner.get(f"{src.path}:{t.line}")
            if fragment and fragment.syntax.intersection(chain.from_iterable(selected)):
                key = selector_name(src, t.start)
                if key and (key in dict(env) or "{" in key):
                    src.varying_selectors.add(t.start)
    # A label default takes its scope from the fragment. Keep the caller's
    # binding separate from the selected spelling, even in nested rows.
    originals = {alias: key for names in (row_inputs, protected) for key, alias in names.items()}
    for fragment in fragments.values():
        for alias in fragment.inputs & originals.keys():
            key = originals[alias]
            if protected.get(key) == alias:
                local_rows[fragment].add(key)
                key = f"`{key}`"
            sites = {site: selected_rows(site).get(alias, alias if owner.get(site) else key)
                     for site in fragment.callers}
            fragment.member(alias, key, sites)
        for key in local_rows[fragment]:
            if fragment.fallbacks.get(key) == (key, {}):
                del fragment.fallbacks[key]
            if key in fragment.inputs and (uses := {site for site in fragment.callers
                                                     if key in inherited.get(site, ())}):
                fragment.member(key, key, {site: "{" + key + "}" if site in uses else key
                                           for site in fragment.callers})
        for site in fragment.callers:
            for key, name in places(fragment, site):
                fragment.member(key, name, {site: quote_place(name)})
    # Static substitution can bind a name supplied in an expression.
    # An ordinary use of that same name still needs the caller's place.
    for src in files.values():
        for line, name in src.trace("fragment_binder"):
            site = f"{src.path}:{line}"
            f = owner.get(site)
            if f and name in words[site] and name not in f.bound:
                if name in f.inputs:
                    f.syntax.add(name)
                elif "{" + name + "}" in f.supplied_columns:
                    f.share({name})
                elif "{" + name + "}" not in f.bound and name not in f.supplied_columns:
                    f.scratch.add(name)

    def prefix(src, fragment, i):
        if uses := prefixes.get((src, fragment, i)):
            return "{" + capture(src, fragment, src.tokens[i].text, uses) + "}"

    bound_inputs = bind_fields(rows, templates_by_site, catalogs, prefix)
    bound_inputs.update(bound_types)
    for src, fragment, i in prefixes:
        t = src.tokens[i]
        if (src, t.start) in bound_inputs:
            continue
        if not t.text.isidentifier() or not src.text.startswith("{", t.end):
            src.review(t.start, "Pass the selected name as a template input")
            continue
        if NAME.match(src.text, t.start).span() not in src.bound_names:
            src.replace(t.start, t.end, prefix(src, fragment, i))
    for (src, _), (family, t, explicit) in braces.items():
        if (src, t.start) in bound_inputs:
            continue
        name = t.text.strip("`")
        if name in family.inputs and (explicit or name not in family.supplied_names):
            src.replace(t.start, t.end, explicit or "{" + name + "}")
    authored_gaps = gaps.copy()
    substitutions.separate_inputs(files, fragments, rows, gaps)
    _bind_callbacks(callbacks, scopes | fragments, linked)
    _value_operations(files, scopes | fragments, operations, local_names, siblings)
    shared_expansions(fragments, rows, authored_gaps, owner)
    for site, fragment in fragments.items():
        _expose(fragment, *rows[site], rows, gaps, scopes)
    _select_templates(files, targets, rows, scopes)
    catalogs.emit()
    trailing_blocks(files, calls)
    return workers
