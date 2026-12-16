"""Retain draft arithmetic widths with explicit conversions at the original use."""
from collections import defaultdict
from dataclasses import dataclass
from functools import cache
from itertools import chain, pairwise
from pathlib import Path
import re

from . import columns, products, substitutions
from .edits import all_spellings, fresh, indent
from .names import fresh_alias, quote_place, type_names
from .assignments import result_slot
from .returns import expand_arm
from .captures import declaration_types, row_path, syntax_names, syntax_scope
from .template_inputs import before_defaults, insert_inputs, parameter_range
from .templates import NAME, argument_start, expand_name

_PROPERTIES = {"min", "max", "bits", "bit_width", "bit_mask", "msb_mask", "is_signed",
               "fraction_bits", "exponent_bits", "exponent_bias"}
_SLOTS = {"masked", "shiftSlot", "predicate", "storedBits"}
_LITERALS = {"bound", "naturalBound", "wrappedMagnitude", "magnitude"}
_ADVISORY = _SLOTS | _LITERALS | {"materialized", "peerSlot", "arm", "receiver", "subtract"}
_BOUND = re.compile(r"(\.\s*(?:min|max))\s*\)*$")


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


def _properties(src):
    """Locate numeric properties and the static aliases that the draft folded to literals."""
    ends = {}
    selectors = {src.tokens[f["selector"]].start: f for f in src.selectors}
    scope = []
    windows = []
    for row in src.rows.values():
        indent = row[0].column
        while scope and scope[-1][0] > indent:
            scope.pop()
        names = {name.strip("{}"): raw for _, name, raw in scope}
        for i, t in enumerate(row):
            if names and t.start in selectors:
                selectors[t.start]["aliases"] = {key: raw for _, key, raw in scope}
            if t.text == "[":
                windows.append(i and row[i-1].end in ends)
            elif t.text == "]" and windows and windows.pop():
                ends[t.end] = None
            elif i and t.text in _PROPERTIES and row[i-1].text == ".":
                # A.min.bits was one endpoint, even when a window followed.
                if t.text in ("min", "max") and [k.text for k in row[i+1:i+3]] == [".", "bits"]:
                    continue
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
                key = "{" + row[k+1].text + "}" if braced else row[k].text
                scope.append((indent, key, raw))
    return ends


def _cast(ty, value, negative):
    if negative:
        value = f"i64.from_bits({value})"
        if ty == "i64":
            return value
    return f"{ty}({value})"


def _fixed_encoding(expr, caller):
    # Outside a template the draft's unique folded value is already fixed.
    if not caller:
        return True
    # An instance can construct a different endpoint at the same location.
    body = re.sub(r"word\s*\(|[()\s]", "", expr).removeprefix("-")
    body = re.sub(r"\[\.\.(?:0[xX][\da-fA-F_]+|\d[\d_]*)\]", "", body)
    value = re.sub(r"(?:\.bits)+$", "", body)
    if value != body and re.fullmatch(r"true|false|0[xX][\da-fA-F_]+|\d[\d_]*", value):
        return True
    root, _, prop = value.rpartition(".")
    if prop not in _PROPERTIES and prop not in ("inf", "nan"):
        return False
    carrier = r"(?:[iu](?:8|16|32|64)|f(?:16|32|64)|bf16|word)"
    return root not in caller and re.fullmatch(carrier, root)


@dataclass(frozen=True)
class _Encoding:
    formal: str
    actual: str
    selector: str
    carrier: str | None = "word"
    indicator: bool = False

    def argument(self, src, row, first, provider, header):
        # Use the authored operand, even when its caller omitted a
        # default. Its nested edits include any new Boolean condition.
        fields = dict(dict(src.trace("template_actuals")).get(row[0].line, ()))
        col, default = fields.get(self.formal, (None, ""))
        if default:
            src, row = provider, header
            formals = dict(field for line, field in src.trace("template_formal") if line == row[0].line)
            at = formals[self.formal]
            first = next(i + 1 for i, t in enumerate(row) if t.column > at and t.text == "=")
            col = row[first].column
        tokens = row[first:]
        stops = {t.end for t in tokens}
        pattern = re.compile(r"\s+".join(map(re.escape, self.actual.split())))
        spans = [m.span() for t in tokens if (col is None or col == t.column)
                 and (m := pattern.match(src.text, t.start)) and m.end() in stops]
        if len(spans) != 1:
            src.review(row[0].start, "pass the encoded value as a separate template input")
            return self.actual
        span, = spans
        if self.indicator:
            return lambda: f"(if {src.apply(span)} then 1 else 0)"
        if self.selector:
            return lambda: f"word(({src.apply(span)}){self.selector})"
        if self.carrier is None:
            return lambda: src.apply(span)
        return lambda: f"{self.carrier}({src.apply(span)})"


def _encoding(expr, caller, predicate):
    # An immediate outside the refinement needs a digit. An instance that
    # computed the same operand must pass its word expression instead.
    source = re.sub(r"[()\s]", "", expr)
    match = re.fullmatch(r"(\w+)(\.bits(?:\[\.\.\{?\w+\}?\])?)", source)
    if not match or match[1] not in caller:
        return None
    selector = re.sub(r"\{(\w+)\}", lambda m: caller.get(m[1], m[0]), match[2])
    return _Encoding(match[1], caller[match[1]], "" if predicate else selector)


@dataclass(frozen=True)
class _Instance:
    site: tuple[Path, int] | None
    bindings: tuple[tuple[str, str], ...]
    parent: "_Instance | None" = None
    local: tuple[tuple[str, str], ...] = ()
    rows: tuple[tuple[tuple[Path, int, int], int, int], ...] = ()

    def outer_call(self):
        use = self
        while use.parent and use.parent.site:
            use = use.parent
        return use


def _invocation(src, calls, scopes=None, indices=None):
    scopes = scopes or {}
    root = scopes.get(0)
    indices = indices or {}
    rows = indices.get(0, ())
    instance = _Instance(None, tuple(sorted(root.items())), rows=rows) if root else None
    for depth, ((caller, row), args) in enumerate(reversed(calls), 1):
        site = src.path_for(caller), row
        args = dict(args)
        env = args | scopes.get(depth, {})
        local = tuple(sorted(env.items())) if env != args else ()
        rows = indices.get(depth, ()) + rows
        instance = _Instance(site, tuple(sorted(args.items())), instance, local, rows)
    return instance


def observed_instance(src, file, line, pos=None, rows=None):
    """Keep each static binding in the template where its selector was written."""
    origins = src.origins.get(file)
    bindings = dict(origins[line - 1][4]) if origins else {}
    site = file, line
    enclosing = src.enclosing(site, pos)
    if rows is None:
        # Selector tables and their cells share the original invocation key.
        return bindings, _invocation(src, enclosing) or _Instance(None, tuple(sorted(bindings.items())))
    calls = src.invocations.get(site, ())
    callers = {tuple(at): dict(env) for at, env in src.static_callers.get(site, ())}
    scopes = {depth: callers[tuple(at)] for depth, (at, _) in enumerate(reversed(calls)) if tuple(at) in callers}
    scopes[len(calls)] = bindings.copy()
    indices = {}
    for (selector, column), (index, env) in reversed(rows):
        depth = len(src.invocations.get((file, selector), ()))
        scopes.setdefault(depth, {}).update(env)
        bindings.update(env)
        at = src.authored(file, selector, column, dedented=False)
        indices[depth] = ((at, selector, index),) + indices.get(depth, ())
    instance = _invocation(src, enclosing, scopes, indices)
    return bindings, instance or _Instance(None, ())


def shared_value(src, instances):
    """Return a spelling that denotes the same value in the provider and each caller."""
    values = set().union(*instances.values())
    if len(values) != 1:
        return None
    value = values.pop()
    if isinstance(value, _Encoding):
        return value
    # Two callers can write the same local alias for different types.
    for use in instances:
        use = use.outer_call() if use else None
        if use and use.site and use.site[0] != src.path:
            here, there = syntax_scope(src), syntax_scope(src.files[use.site[0]])
            if any(here.get(n) != there.get(n) for n in syntax_names(value)):
                return None
    return value


def _template_input(provider, head, base, actual, partial):
    key = head, tuple(actual.items()), partial.site if partial else None
    if key in provider.instance_inputs:
        return provider.instance_inputs[key]
    if shared := provider.shared_templates.get(head[1]):
        name = actual[next(iter(shared.sites))]
        bound = {t.text for t in provider.tokens if provider.template_lines.get(t.line, t.line) == head[1]}
        if base == "operand_type" and (name in bound or any(actual[site] != name for site in shared.sites)):
            name = fresh(bound | set(provider.instance_inputs.values()), base)
        if isinstance(name, str) and re.fullmatch(r"[A-Za-z_]\w*", name) and name not in bound:
            shared.supply(["syntax " + name], lambda site: [actual[site]])
            provider.instance_inputs[key] = name
            return name
    used = provider.spellings | set(provider.instance_inputs.values())
    name, index = base, 1
    while name in used:
        name, index = f"{base}{index}", index + 1
    if partial:
        # Each selected fragment constrains only the callers that reached it.
        # A selector that needs no width ignores the extra syntax.
        for formal, fields in partial.widths:
            if all(fields.get(site, v) == v for site, v in actual.items()):
                fields.update(actual)
                return formal
        partial.widths.append((name, actual))
        fields = actual
        actual = {site: lambda site=site: fields.get(site, "word") for site, _ in partial.selections}
    provider.instance_inputs[key] = name
    row = provider.rows[head[1]]
    first, end = parameter_range(provider, row)
    family = row[first - 2].text == "family"
    row = row[:end]
    front = head[1] in provider.added_defaults or any(t.text == "=" for t in row[first:])
    positions = {}
    if front and any(isinstance(v, _Encoding) and v.carrier is None for v in actual.values()):
        positions = before_defaults(provider, head, actual)
        front = not positions
    insert_inputs(provider, row, first, [name if family else "syntax " + name], front, positions.get(head))
    for site, value in actual.items():
        file = provider.files[site[0]]
        args = file.rows[site[1]]
        first = argument_start(args)
        if isinstance(value, _Encoding):
            value = value.argument(file, args, first, provider, row)
        insert_inputs(file, args, first, [value], front, positions.get(site))
    return name


def instance_arguments(src, requests, *, caller_scope=False, unused=None):
    """Share a formal among operands needing the same value at every template use."""
    if not requests:
        return {}

    stages = defaultdict(lambda: (defaultdict(dict), {}))

    def select(provider, pos, base, instances, branch=None):
        row = provider.position(pos)[0]
        kind = base.rsplit("_", 1)[-1]
        parameter = base == "parameter_type"
        caller_input = base in ("frame_storage", "selected_interface", "selected_worker", "selected_group",
                                "receiver", "selected_column") or (
            parameter and f"{provider.path}:{row}" not in provider.parameter_scopes)
        if base == "selected_column":
            wants = set.union(*instances.values())
            local = wants & {name for name, (a, b) in provider.type_projections.items() if a < row <= b}
            if local:
                if len(wants) == 1:
                    return wants.pop()
                # A local column is unavailable in an outer caller. Pass
                # only its alternative across that boundary and select the
                # operand at this call, together with the other local inputs.
                external = "_"
                if local != wants:
                    outer = {u: values - local or {"_"} for u, values in instances.items()}
                    external = select(provider, pos, base, outer, branch)
                    if not external:
                        return
                shapes, active = stages[provider, row]
                slot = len(active)
                active[slot] = "_"
                for use, values in instances.items():
                    bindings = {v if v in local else external for v in values}
                    if len(bindings) != 1:
                        provider.review(pos, "choose which column supplies this type")
                        return
                    shapes[use][slot] = bindings.pop()
                return lambda: active.get(slot, "_")
        specialized = caller_input or parameter or base in (
            "operand_type", "choice_type", "type_arity", "frame_arity", "selected_frame", "selected_template",
            "receiver_mode", "worker_mode", "column_mode", "worker")
        if all(u.site == (provider.path, row) for u in instances):
            if ty := columns.argument_type(provider, instances, kind):
                return ty
            # Syntax written inside an expand belongs to its enclosing family.
            if all(u.parent for u in instances):
                parents = defaultdict(set)
                for use, values in instances.items():
                    parents[use.parent].update(values)
                return select(provider, pos, base, parents)
        # A static number became a literal in the draft. Reusing its
        # name can supply a stored word where an immediate offset is needed.
        direct = base in ("integer_operand", "integer_offset", "selected_operand")

        def inputs(use):
            if direct or parameter:
                return use.bindings if use.site else ()
            return use.local or use.bindings

        common = set.intersection(*({key + suffix for key, arg in inputs(use) for suffix in ("", ".from_bits")
                                     if values == {arg + suffix}}
                                    for use, values in instances.items()))
        # The template input can itself be a column that replaced
        # this operand. Bind its value outside that row instead.
        # An unrelated numeric input can match all observed arities.
        reuse = base not in ("selected_operand", "selected_expression", "type_arity", "frame_arity", "receiver_mode", "worker_mode", "column_mode",
                             "selected_interface", "selected_group", "row_list")
        if len(common) == 1 and reuse:
            return common.pop()
        # Workers and named storage retain the caller's scope even when uniform.
        uniform = (caller_scope and (caller_input or base == "worker") and row in provider.template_lines
                   and len(set.union(*instances.values())) == 1)
        if provider.column_inputs and not uniform and (specialized or direct):
            def choose(at, uses, materialized):
                # A generated parameter would be out of scope in the caller's list.
                if materialized and caller_input and len(names := set.union(*uses.values())) == 1:
                    return names.pop()
                value = None if caller_input and row in provider.template_lines else shared_value(provider, uses)
                return value if isinstance(value, str) else select(provider, at, base, uses, branch)
            if value := columns.operand_column(provider, pos, instances, choose, kind, unused, reuse=reuse):
                return value
        head = provider.path, provider.template_lines.get(row, row)
        observed = {(u.site, u.bindings) for u in instances}
        shared = provider.shared_templates.get(head[1])
        partial = None
        calls = src.template_calls[head]
        complete = observed == calls or (unused is not None and observed < calls)
        if not calls or not complete:
            if branch and base == "operand_type":
                plan, leaf = branch
                needed = {k for k, targets in plan.selections.items() if leaf in targets}
                if calls == plan.selections.keys() and needed == observed:
                    partial = plan
            if partial is None:
                provider.review(pos, f"pass a separate {base.replace('_', ' ')} to each template instance")
                return
        inputs = defaultdict(dict)
        for use, values in instances.items():
            inputs[use.site].setdefault(use.parent, set()).update(values)
        # A static guard can skip every call to this worker at a written site.
        actual = {site: unused for site, _ in sorted(calls)} if unused is not None else {}
        for site, parents in sorted(inputs.items()):
            caller = src.files[site[0]]
            # Pass lexical selections through enclosing templates. A
            # generated declaration has row bindings but no caller site.
            relay = caller_scope and base != "receiver_mode" and any(p and p.site for p in parents)
            value = None if relay else shared_value(caller, parents)
            if value is None and parameter:
                # A generic binder belongs to this declaration, even when the
                # declaration itself came from another expansion.
                local = caller.parameter_scopes.get(f"{site[0]}:{site[1]}", {})
                choices = set.union(*parents.values())
                if len(choices) == 1 and choices.issubset(local.values()):
                    value = choices.pop()
            if value is None:
                # The same expand line ran inside several instances of a
                # family. Pass its enclosing formal through to the fragment.
                if None in parents:
                    choices = {u: v for u, v in instances.items() if u.site == site}
                    if specialized and (ty := columns.argument_type(caller, choices, kind)):
                        actual[site] = ty
                        continue
                    provider.review(pos, f"pass a separate {base.replace('_', ' ')} to each template instance")
                    return
                target = (shared.sites[site], head) if shared and site in shared.sites else None
                value = select(caller, caller.rows[site[1]][0].start, base, parents, target)
                if value is None:
                    return
            actual[site] = value
        return _template_input(provider, head, base, actual, partial)

    result = {role: value for role, request in requests.items()
              if (value := select(src, *request)) is not None}
    for (provider, line), (shapes, active) in stages.items():
        worker_variants(provider, line, shapes.items(), kind="column_mode", active=active)
    return result


def static_digits(src, sites):
    """A static integer expression may receive either a predicate or a number."""

    def project(_src, _form, terms, _uses):
        digits = [columns.DIGITS.get(t, t) for t in terms]
        return digits if digits != terms else None

    def argument(pos, key, owners=None):
        predicates = set()
        for owner in owners or ():
            if owner:
                _, use = observed_instance(src, *owner, pos)
                predicates.add((use.site, use.bindings))
        header = src.template_lines.get(src.position(pos)[0])
        inputs, converted = {}, 0
        for site, args in src.template_calls[src.path, header]:
            if (v := dict(args).get(key)) is None:
                return
            digit = columns.DIGITS.get(v.strip("() "))
            predicate = (site, args) in predicates
            converted += bool(digit or predicate)
            if digit:
                term = digit
            elif predicate or v.startswith("("):
                term = _Encoding(key, v, "", None, indicator=predicate)
            else:
                term = v
            inputs[_Instance(site, args)] = {term}
        outer = columns.outer_arguments(src, key, "digit", inputs, project)
        # One predicate at every call can be converted in the template.
        if not outer and (not converted or (owners is not None and converted == len(inputs))):
            return
        inputs.update(outer)
        return instance_arguments(src, {pos: (pos, "integer_operand", inputs)}).get(pos)

    return columns.digit_rows(src, sites, argument)


def _static_bounds(src):
    for start, (path, (_, (_, end))) in src.trace("static_bound"):
        source = src.files.get(Path(path), src)
        file, line, col = source.authored(path, *end)
        if file == src.path and src.offset(line, col) > start:
            yield start, src.offset(line, col)
    for _, (line, (col, end)) in src.trace("static_bound_raw"):
        yield src.offset(line, col), src.offset(*end)


def _bound_carriers(instances, wrapping):
    # A word consumer subtracted the magnitude of a negative endpoint
    # from zero. Under wrapping arithmetic it received the raw encoding.
    if not wrapping:
        return instances
    return {key: {"word.from_bits"} if key in wrapping and types == {"word"} else types
            for key, types in instances.items()}


def _fixed_value(src, raw, span, instances):
    expr = raw.get(span[1]) or src.text[span[0]:span[1]]
    values = set().union(*instances.values())
    if len(values) == 1 and all(not use.site or _fixed_encoding(expr, dict(use.bindings)) for use in instances):
        return values.pop()
    return None


def _row_bindings(rows):
    return {k: v for _, (_, row) in reversed(rows) for k, v in row}


def _local_type(value, outer, root):
    """An array rooted at a rebound type would pick up its dimensions twice."""
    selected = outer.get(root)
    if selected and (value == selected or value.startswith(selected + "[")):
        return root + value[len(selected):]
    return value


def _observed_tables(src, forms):
    """Keep the draft's row order, including repeated cells and omitted lists."""
    tables = defaultdict(dict)
    for t, (calls, (env, (selected, context))) in src.observed_rows:
        if t not in forms:
            continue
        form = forms[t]
        # A position binder is separate from the collection's columns.
        rows = [row[-len(form["fields"]):] for row in selected]
        if form["rows"] and rows == src.bindings["tables"].get(t.text):
            rows = [row.copy() for row in form["rows"]]  # Keep earlier schema edits.
        if context:
            (file, line), steps = context
            _, scope = observed_instance(src, src.locate(file), line, t.start, rows=steps)
            if steps and (types := form.get("type_columns", {}).get((file, line))):
                outer = dict(scope.local)
                enclosing = _row_bindings(steps)
                for j, roots in types.items():
                    for row, root in zip(rows, roots):
                        value = row[j]
                        row[j] = _local_type(value, outer, root)
                        local = _local_type(value, enclosing, root)
                        if local != value:
                            form.setdefault("bound_types", {}).setdefault(scope, {})[local] = value
        else:
            # A declaration carries the family's bindings before its procedures exist.
            line = None
            scope = _invocation(src, calls, {len(calls): dict(env)})
        key = _invocation(src, calls), scope, (line, tuple(map(tuple, rows)))
        if key not in tables[t]:
            if links := form.get("catalog_cells"):
                caller = src.path_for(calls[-1][0][0])
                rows = [[links.get((caller, cell), cell) for cell in row] for row in rows]
            tables[t][key] = rows
    if src.inner_cells:
        # A procedure has no template caller to supply different lists.
        direct = defaultdict(set)
        for site, bounds in src.trace("selector_range"):
            direct[tuple(site)].add(tuple(bounds))
        for t in forms:
            if t not in tables and len(bounds := direct[t.line, t.column]) == 1:
                rows = [[str(i)] for i in range(*next(iter(bounds)))]
                use = _Instance(None, ())
                tables[t][use, use, (t.line, ())] = rows
    return tables


def _numeric_rows(src):
    """Block selectors whose value and optional position are both numeric."""
    ts = src.tokens
    for loop in src.selectors:
        if len(loop["fields"]) != 1 or ts[loop["first"] - 1].text == "=>":
            continue
        terms = [t.text for t in ts[loop["selector"]:loop["first"]]]
        if ".." in terms or terms[0] == "[" and all(t.isdecimal() or t in ("[", ",", "]") for t in terms):
            head = ts[loop["head"]]
            yield (src.path, head.line, head.column), loop


def _inner_cells(src):
    """Follow the checked substitutions of a single name or hole at each use."""
    def path(owner, rows):
        return (tuple(owner), *row_path(rows))

    @cache
    def skipped_lines(file):
        provider = src.files.get(src.path_for(file))
        return provider.skipped_lines if provider else ()

    sites = defaultdict(dict)
    workers = set(src.trace("worker_cell"))
    hidden = set()
    for at, (owner, (rows, (member, (take, value)))) in src.trace("inner_operand"):
        pos = src.offset(*at)
        name = NAME.match(src.text, pos)
        if not name or pos in src.input_patterns or pos in src.row_codes:
            continue
        # A compound spelling can deliberately assemble an inner binder.
        key = name[0].strip("{}")
        if not key.isidentifier() or owner[1] in skipped_lines(owner[0]):
            continue
        origins = src.origins.get(src.locate(owner[0]))
        env = origins[owner[1] - 1][4] if origins else {}
        supplied = env.get(name[0], env.get(key))
        outer = _row_bindings(rows[1:])
        if supplied and supplied not in outer:
            supplied = supplied.strip("{}")
        # Keep a direct column read in the caller's scope. A second
        # selection must account for types rebound by enclosing rows.
        read = pos, (tuple(owner), value.partition("[")[0])
        if take and (read in src.type_reads or read in src.type_cells):
            if supplied == take:
                continue
            root = src.type_operands.get((pos, tuple(owner), row_path(rows)))
            value = _local_type(value, outer, root)
        if supplied in outer and take in (supplied, outer[supplied]):
            # The inner loop can bind either the caller's column or
            # the name it just selected. Preserve the resulting value.
            hidden.add(name.span())
        if supplied and supplied == take and "{" + supplied + "}" in outer:
            # A written hole read the inner bare column. Keep the
            # formal so each invocation still supplies its own name.
            target = key
        elif supplied not in outer and key not in outer and "{" + key + "}" not in outer:
            continue
        else:
            target = name[0] if take in (name[0], key) else take
        # Bare reads that bypassed a worker usually become {name}.
        # A distinct brace binding can shadow that spelling as well.
        if ((pos, name[0]) in workers
                and any(k == "{" + key + "}" for _, (_, env) in rows for k, _ in env)):
            hidden.add(name.span())
        route = path(owner, rows)
        sites[name.span(), member][route] = target, value, rows

    for name, owner, rows, member, label in chain(substitutions.selected_labels(src), src.protected_labels):
        hidden.add(name.span())
        sites[name.span(), member][path(owner, rows)] = None, label, rows

    @cache
    def enclosing():
        # A guard can skip the final read after the row header has
        # run. Retain those positions for an unchanged caller input.
        contexts = defaultdict(dict)
        for event in ("inner_operand", "worker_label", "row_code"):
            for _, ((file, _), (rows, _)) in src.trace(event):
                for i, ((line, _), _) in enumerate(rows):
                    use = src.locate(file), line
                    outer = rows[i + 1:]
                    contexts[use][path(use, outer)] = outer
        return contexts

    expansions = defaultdict(dict)
    cells, skipped = [], set()
    if sites:
        for file, origins in src.origins.items():
            omitted = skipped_lines(file)
            for i, (source, line, _, _, env) in enumerate(origins, 1):
                if env and (source or file) == str(src.path):
                    if i in omitted:
                        skipped.add(line)
                    elif hidden:
                        expansions[line][file, i] = env
    for (span, member), reads in sites.items():
        written = src.text[span[0]:span[1]]
        if span not in hidden and not any(target and target != written for target, _, _ in reads.values()):
            continue
        # A deeper row can reread the name or leave the selection intact.
        inner, leaves = {}, {}
        for route in sorted(reads, key=len):
            target, value, rows = reads[route]
            parent = route[:-1]
            if span in hidden:
                inner[route] = None, value
            elif target:
                file = src.locate(route[0][0])
                header = src.authored(file, *route[-1][0], dedented=False)
                inner[route] = header, target
            else:
                inner[route] = inner.get(parent, (None, written))
            leaves.pop(parent, None)
            leaves[route] = inner[route], value, rows
        code = src.row_codes.get(span[0])
        if not member and span in hidden and (not code or code[0][3] == "expression"):
            # Include instances that read the same input without a
            # second selection. Their original argument remains valid.
            supplied = expansions[src.position(span[0])[0]]
            selected = {(src.locate(file), i) for (file, i), *_ in reads}
            for use in sorted(supplied.keys() - selected):
                env = supplied[use]
                if value := env.get(written, env.get(written.strip("{}"))):
                    if code:
                        value = substitutions.RowExpression(use, value)
                    for route, rows in enclosing().get(use, {(use,): []}).items():
                        leaves[route] = (None, value), value, rows
        cells.append((span, member, leaves))
    return cells, skipped


def _operand_roles(src, pos, readings, names):
    """Bring each checked row's selected names into the expression."""
    targets, calls = defaultdict(lambda: defaultdict(set)), defaultdict(set)
    for _, owner, key, value in readings:
        targets[key][owner].add(value)
        calls[key, owner.site].add(value)
    # A name fixed at each call can travel in the expression itself.
    varying = {key for (key, _), values in calls.items() if len(values) > 1}
    requests = {k: (pos, "selected_group" if k[-1] == "catalog" else "selected_operand", targets[k])
                for k in sorted(varying)}
    roles = instance_arguments(src, requests, unused="_")
    if roles and (line := src.template_lines.get(src.position(pos)[0])):
        # Name the column at the caller as well. Its spelling must be
        # distinct from any outer column supplying one of its cells.
        head = src.path, line
        marks = src.operand_marks[head]
        columns = {name for form in src.column_inputs for name in form.get("extra", ())}
        for name in sorted(columns.intersection(roles.values()) - marks.keys()):
            marks[name] = fresh(names, "selected_" + name)
            actual = {site: marks[name] for site, _ in sorted(src.template_calls[head])}
            _template_input(src, head, name, actual, None)
        roles = {k: marks.get(v, v) for k, v in roles.items()}
    return {k: "{" + v + "}" if v.isidentifier() else v for k, v in roles.items()}


def _operand_values(src, pos, choices):
    # The catalog and field of one read can come from different callers.
    # Keep a name inside a call if it varies within any one caller row.
    uses = [(use, key, value) for use, operands in choices.items()
            for operand in operands for key, value in operand.readings(src)]
    cells = defaultdict(set)
    for owner, key, value in uses:
        while owner.parent:
            cells[owner.site, key, owner.parent].add(value)
            owner = owner.parent
    local = {(site, key) for (site, key, _), values in cells.items() if len(values) > 1}
    scopes = defaultdict(list)
    for use, key, value in uses:
        site, owner = None, use
        while owner.parent and (owner.site, key) not in local:
            site, owner = owner.site, owner.parent
        scopes[site].append((use, owner, key, value))
    occupied = all_spellings(src.files.values()) if scopes else set()
    roles = defaultdict(dict)
    for site, readings in scopes.items():
        caller = src.files[site[0]] if site else src
        at = caller.rows[site[1]][0].start if site else pos
        names = _operand_roles(caller, at, readings, occupied)
        for use, _, key, value in readings:
            roles[use][key] = names.get(key, value)
    return {u: {v.render(src, pos, roles[u]) for v in operands} for u, operands in choices.items()}


def _range_operand(src, span, leaves, ranges):
    """Let each enclosing row choose a place without unrolling the numeric range."""
    ts = src.tokens
    i = src.index_at(span[0])
    loops = {site: loop for site, loop in src.numeric_rows.items() if loop["first"] <= i < loop["stop"]}
    if not loops:
        return
    outside = ts[next(iter(loops.values()))["head"]]
    at = outside.start
    written = src.text[slice(*span)]
    key = written.strip("{}")
    choices, required = {}, set()
    for route, (target, value, rows) in leaves.items():
        if target[0] and target[0] not in loops:
            return
        file, line = route[0]
        file = src.locate(file)
        scopes = {src.authored(file, *tag, dedented=False): (j, dict(row))
                  for j, (tag, (_, row)) in enumerate(rows)}
        n = max((j + 1 for site, (j, _) in scopes.items() if site in loops), default=0)
        outer = rows[n:]
        _, use = observed_instance(src, file, line, span[0], outer)
        env = dict(use.bindings)
        name = next((v for _, (_, row) in outer for k, v in row if k.strip("{}") == key), None)
        if name is None:
            if outside.line not in src.template_lines:
                return
            at = src.rows[src.template_lines[outside.line]][0].start
            name = expand_name(written, env)[1]
        observed = src.range_reads.get((span[0], file, line), ())
        for site in reversed(loops):
            labels = src.static_scopes[f"{site[0]}:{site[1]}"][2]
            roles = {expand_name(k, env)[1]: k for k in labels}
            field = name if name in roles else name.strip("{}")
            # A direct read has only a column site. After another
            # substitution, match the final value on this exact row.
            bound = (site, field) in observed if value == name else (
                site in scopes and scopes[site][1].get(field) == value)
            if field in roles and bound:
                role = roles[field]
                place = src.renamed_columns.get((site, role.strip("{}")), role)
                required.add(site)
                break
        else:
            if value != name:
                return
            place = written
        if choices.setdefault(use, place) != place:
            return
    if not required:
        return
    if len(set(choices.values())) == 1:
        return next(iter(choices.values()))

    # All places must be in scope when the selected name is bound.
    site = max(required, key=lambda s: loops[s]["first"])
    loop = loops[site]
    head = ts[loop["head"]]
    body = ts[loop["first"]], ts[loop["stop"] - 1]
    prefix, slots = ranges.get(body, ("", {}))
    marks = {use: {slots.setdefault(place, str(len(slots)))} for use, place in choices.items()}
    request = {span: (at, "selected_operand", marks)}
    if mark := instance_arguments(src, request, unused="_").get(span):
        if not prefix:
            prefix = "picked_"
            while any(prefix in f.text for f in src.files.values()):
                prefix += "_"
            # The fresh selector shares a private root with each read.
            # A nested loop can bind the same authored label again.
            prefix += str(head.line) + "_"
            if head.line in src.template_lines:
                prefix += "{" + mark + "}_"
            ranges[body] = prefix, slots
        return prefix + "{" + mark + "}"


def _inner_operands(src):
    edits, operands, selected, callers = {}, {}, {}, {}
    ranges = {}
    for span, member, leaves in src.inner_cells:
        if not leaves:  # Every expansion skipped this arm.
            continue
        if not member and (span in src.bound_names or span[0] in src.varying_selectors):
            continue
        # Identical spellings can bind different places through a relay.
        caller_label = member and span[0] in src.caller_labels
        targets = {src.renamed_columns.get(target, target[1]) for target, _, _ in leaves.values()}
        if member and not caller_label and len(literals := {value for _, value, _ in leaves.values()}) == 1:
            edits[span, False] = literals.pop()
            continue
        # A hidden binding or imported catalog keeps its caller's scope even if uniform.
        code = span[0] in src.row_codes
        row = src.position(span[0])[0]
        caller_name = not member and row in src.template_lines and any(
            (header is None and key not in src.worker_roles.owned.get(route[0], ()))
            or (code and src.locate(route[0][0]) != str(src.path))
            for route, ((header, key), _, _) in leaves.items())
        expression = code and src.row_codes[span[0]][0][3] == "expression"
        if len(targets) == 1 and not (caller_name or caller_label or expression):
            edits[span, member] = targets.pop()
            continue
        if not code and not member and (operand := _range_operand(src, span, leaves, ranges)):
            edits[span, member] = operand
            continue
        values = defaultdict(set)
        for route, (_, value, rows) in leaves.items():
            file, line = route[0]
            _, use = observed_instance(src, src.locate(file), line, span[0], rows)
            values[use].add(value)
        if caller_name or caller_label or expression:
            requests = callers
        elif code or row in src.skipped_inputs:
            requests = selected
        else:
            requests = operands
        if expression:
            kind, values = "selected_expression", _operand_values(src, span[0], values)
        else:
            kind = "selected_group" if caller_name else "selected_operand"
        requests[span, member] = span[0], kind, values
    for (first, last), (prefix, places) in ranges.items():
        substitutions.bind_row(src, first, last, {place: prefix + n for place, n in places.items()})
    edits.update(instance_arguments(src, operands))
    # Leave skipped calls and positions empty, even on identical rows.
    # The resolver also records every active caller label and code read.
    edits.update(instance_arguments(src, callers, caller_scope=True, unused="_"))
    edits.update(instance_arguments(src, selected, unused="_"))
    for (span, member), name in edits.items():
        src.input_patterns.add(span[0])
        src.replace(*span, "{" + name + "}" if member and not name.startswith("{") else name)


def _caller_rows(src, methods):
    """Edit each caller's ordered rows before passing them to the selector."""
    tokens = src.tokens
    selected = set(src.row_workers.values())
    selected.update(src.token_index[at] for at in src.varying_selectors)
    # A projected column can carry a place local to the fragment's
    # caller. Supply the original selector there, before inner rows.
    src.renamed_columns = {}
    src.numeric_rows = dict(_numeric_rows(src))
    src.inner_cells, src.skipped_inputs = _inner_cells(src)
    if src.inner_cells or src.trace("inner_operand"):
        reads = {src.offset(*at) for at, _ in src.trace("inner_operand")}
        places = set(src.trace("member_shadows"))
        positions = {pos: name[0].strip("{}") for pos, (_, place) in places if pos in reads
                     and (name := NAME.match(src.text, pos)) and name[0].strip("{}") != place}
        # Only a label selected inside the loop needs a column in its input.
        labels = {pos for pos, _ in src.trace("worker_label")}
        for (pos, end), _, leaves in src.inner_cells:
            if (pos in labels and any(rows for _, _, rows in leaves.values())
                    and len({route[0] for route in leaves}) > 1):
                positions[pos] = src.text[pos:end].strip("{}")
        fragments = {t.line for t in tokens if t.text == "fragment"}
        worker_cells = {pos for pos, _ in src.trace("worker_cell")}
        for pos, key in positions.items():
            i = src.index_at(pos)
            if src.template_lines.get(tokens[i].line) not in fragments:
                continue
            for form in reversed(src.selectors):
                if form["first"] <= i < form["stop"] and any(k.strip("{}") == key for k in form["fields"]):
                    # An inline worker cell can name a private local or
                    # a formal that does not exist in the caller.
                    if pos in worker_cells and tokens[form["selector"]].text == "[":
                        break
                    selected.add(form["selector"])
                    src.varying_selectors.add(tokens[form["selector"]].start)
                    break
    external = {t for t, (calls, _) in src.observed_rows
                if any(src.locate(file) != str(src.path) for (file, _), _ in calls)}
    # An inline list in an imported template would bind new worker names
    # in the provider. Let the caller supply these rows too.
    for head in methods:
        i = src.index_at(head)
        selected.update(s["selector"] for s in src.selectors
                        if tokens[s["selector"]] in external and s["first"] <= i < s["stop"])
    forms = {tokens[s["selector"]]: s for s in src.selectors
             if s["selector"] in selected or
             not s["cells"] and (not s["rows"] or tokens[s["selector"]] in external)}
    tables = _observed_tables(src, forms)
    if not tables:
        return {}, {}
    # A reread selector needs its checked rows, including any added columns.
    src.varying_selectors.update({span[0] for span, member, _ in src.inner_cells if not member}
                                 & {t.start for t in tables})
    workers = {}
    for pos, source in {(pos, source) for pos, source, _, _ in src.value_calls}:
        if any(forms[t]["first"] <= src.token_index[pos] < forms[t]["stop"] for t in tables):
            workers[pos, source] = _invocation(src, src.enclosing(source, pos))
    src.column_inputs = [s for s in src.column_inputs if tokens[s["selector"]] not in tables]
    for selector, uses in tables.items():
        rows = list(chain.from_iterable(uses.values()))
        owners = [use for (use, _, _), table in uses.items() for _ in table]
        positions = [(line, i, scope.rows)
                     for (_, scope, (line, _)), table in uses.items() for i in range(len(table))]
        src.column_inputs.append(dict(forms[selector], rows=rows, uses=owners, positions=positions, contextual=True))
    src.column_inputs.sort(key=lambda s: s["selector"])
    return tables, workers


def _selector_integers(src):
    """Recover the untyped bindings visible when each lexical list or table was selected."""
    forms = {src.tokens[f["selector"]].start: f for f in src.column_inputs if f["contextual"] and f.get("aliases")}
    if not forms:
        return
    callers = defaultdict(set)
    for file, (line, (call, names)) in src.trace("selector_use"):
        callers[line, tuple(sorted(dict(names).items()))].add((src.path_for(file), call))
    for site, (owner, names) in src.trace("selector_numbers"):
        pos = src.offset(*site)
        if not (form := forms.get(pos)):
            continue
        env = dict(names)
        if owner:
            users = [observed_instance(src, src.locate(owner[0]), owner[1], pos)[1]]
        else:
            # A declaration selector runs before the generated procedure exists.
            calls = src.template_calls[src.path, src.template_lines.get(site[0])]
            sites = callers[site[0], tuple(sorted(env.items()))]
            users = [_Instance(at, args) for at, args in calls if at in sites and dict(args).items() <= env.items()]
            if not users:
                users = [_Instance(None, ())]
        for name in form["aliases"].keys() & env.keys():
            if env[name].isdigit():
                samples = form.setdefault("scalars", {}).setdefault(name, [])
                samples.extend((use, env) for use in users)


def _table_input(src, selector, uses, end, form):
    """One invocation can select several named tables in an outer loop."""
    def argument(role, inputs):
        request = {selector: (selector.start, role, inputs)}
        return instance_arguments(src, request, caller_scope=True, unused="_").get(selector)

    def sites(use):
        return (sites(use.parent) if use.parent else ()) + (use.site,)

    values, written = defaultdict(set), defaultdict(set)
    for (use, _, _), rows in uses.items():
        value = "[" + ", ".join(" ".join(row) for row in rows) + "]"
        values[use].add(value)
        written[sites(use)].add(value)
    if all(len(lists) == 1 for lists in written.values()):
        # An inner selector can read a new column of its outer row.
        # Those names exist only inside the enclosing loop.
        i = src.token_index[selector.start]
        outer = {k for f in src.column_inputs if f["first"] <= i < f["stop"] for k in f.get("extra", ())}
        lists = set.union(*values.values())
        local = all(use.site is None for use in values)
        if len(lists) == 1 and (local or any(v in outer for row in next(iter(uses.values())) for v in row)):
            name = lists.pop()
        else:
            name = argument("row_list", values)
        if not name:
            return

        def supplied(render):
            # Each checked list already includes the catalog reads in its bounds.
            for at, (width, _) in src.selector_marks.items():
                if selector.start <= at < end:
                    render(at, at + width)
            return name

        return supplied

    names = {}
    inputs = defaultdict(set)
    for (use, selected, _), rows in uses.items():
        path, line = sites(use)[0]
        owner = src.files[path]
        at = next(t.start for t in reversed(owner.tokens) if t.line <= line and t.column == 1)
        # A module table leaves the scope of the enclosing selectors.
        # Restore their type choices, including columns added for forwarded operands.
        if bindings := form.get("bound_types", {}).get(selected):
            outer = form.get("outer_columns", {})
            rows = [[bindings.get(outer.get(cell, cell), cell) for cell in row] for row in rows]
        key = path, at, tuple(map(tuple, rows))
        if key not in names:
            name = names[key] = fresh(owner.spellings | owner.new_tables, "rows")
            owner.new_tables.add(name)
            body = "".join("  " + " ".join(row) + "\n" for row in rows)
            owner.replace(at, at, f"static table {name}\n{body}", order=-1)
        inputs[selected].add(names[key])
    return argument("selected_group", inputs)


def _branch_rows(src, line, active, forms, conditions):
    row = [src.tokens[i] for i, _ in src.call_positions(line)]
    end = row[-1].end
    pad = " " * (row[0].column - 1)
    alternative = row[0].text == "else"
    head = row[1] if alternative else row[0]
    if head.text in ("if", "while", "static"):
        end = substitutions.chain_end(src, row)
    start = src.offset(row[0].line)

    def branches(render):
        result = []
        for shape, condition in zip(forms, conditions):
            active.clear()
            active.update(shape)
            body = pad + render(head.start, end) if alternative else render(start, end)
            result.append(f"static if {condition}\n" + indent(body, "  "))
        active.clear()
        joined = pad + ("\n" + pad).join(result)
        if alternative:
            return render(start, head.start).rstrip() + "\n" + indent(joined, "  ")
        return joined
    src.replace(start, end, branches, order=-3)


def worker_variants(src, line, slots, *, kind="worker_mode", active=None):
    """Emit static alternatives only when bindings differ across calls or rows."""
    forms, choices = [], defaultdict(set)
    for use, shape in slots:
        if shape not in forms:
            forms.append(shape)
        choices[use].add(str(forms.index(shape)))
    if active is None:
        active = {}
    if len(forms) == 1:
        active.update(forms[0])
    else:
        request = src.rows[line][0].start, kind, choices
        mode = instance_arguments(src, {line: request}, unused="0").get(line)
        if not mode:
            return (), active
        conditions = [f"{mode} == {i}" for i in range(len(forms))]
        _branch_rows(src, line, active, forms, conditions)
    return forms, active


def _worker_modes(src):
    """Name the checked slots in worker scope. Stage only rows whose owners vary."""
    for line, sites in src.worker_roles.grants.items():
        if not any(sites.values()):
            continue
        aliases = src.renamed_formals.get(src.template_lines.get(line), {})
        roles = ((observed_instance(src, *site)[1], {key: quote_place(n) for key, n in slots.items()})
                 for site, slots in sites.items())
        forms, active = worker_variants(src, line, roles)
        for pos in {p for form in forms for p, _ in form}:
            token = src.token_at(pos)
            gap = src.text.startswith("..", pos)
            span = pos, pos+2 if gap else token.end

            def operand(render, active=active, aliases=aliases, token=token, gap=gap, span=span):
                original = render(*span)
                if not gap:
                    return active.get((token.start, token.text), original)
                # A forwarded range may already spell renamed formals.
                supplied = {aliases.get(key, "{" + key + "}"): value for (at, key), value in active.items()
                            if at == token.start}
                return "".join(supplied.get(word, word) for word in re.split(r"([, ]+)", original))

            src.replace(*span, operand, order=-2)


def _stage_branches(src, line, groups):
    """Keep each caller’s slot counts and receiver modes in the written scope."""
    layouts = defaultdict(dict)
    for span in groups:
        _, counts = src.bound_names[span][0]
        for owner, site, rows, width in counts:
            _, use = observed_instance(owner, *site, rows=rows)
            layouts[use][span] = int(width)
    forms = sorted({tuple(sorted(size.items())) for size in layouts.values()})

    # A defaulted operand can sit inside a staged receiver. Render both
    # through the edit tree so their order and indentation survive.
    active = {}
    for span, (_, *slots) in groups.items():
        def selected(render, span=span, slots=slots):
            n = active.get(span)
            if n is None:
                return render(*span)
            receiver = src.receiver_variants.get(span)
            return receiver(render, n) if receiver else ", ".join(slots[:n])
        src.replace(*span, selected, order=-2)

    conditions = [" && ".join(dict.fromkeys(f"{groups[span][0]} == {n}" for span, n in shape))
                  for shape in forms]
    _branch_rows(src, line, active, forms, conditions)


def _selected_cells(src):
    if not src.selectors and not src.value_calls and not src.bound_names:
        return {}
    _, workers = src.caller_rows
    requests = {}
    for span, groups in src.bound_names.items():
        for i, (kind, calls) in enumerate(groups):
            choices = defaultdict(set)
            # A static table reads a complete storage marker as one quoted cell.
            table = kind == "frame_storage" and len({t for _, _, _, t in calls}) > 1
            for owner, site, rows, target in calls:
                pos = span[0] if owner is src and kind == "selected_operand" else None
                _, use = observed_instance(owner, *site, pos=pos, rows=rows)
                choices[use].add(f"`{target}`" if table and target.startswith("%") else target)
            requests[span, i] = span[0], kind, choices
    selected = defaultdict(list)
    for (span, _), name in instance_arguments(src, requests, caller_scope=True, unused="_").items():
        selected[span].append(name)
    variants = defaultdict(dict)
    for span, names in selected.items():
        if line := src.frame_variants.get(span):
            variants[line][span] = names
        elif callable(names[0]):
            src.replace(*span, lambda _, read=names[0]: read())
        else:
            src.replace(*span, ", ".join(names))
    for line, groups in variants.items():
        _stage_branches(src, line, groups)
    if src.value_calls:
        columns.quoted_workers(src, workers, instance_arguments)
    _selector_integers(src)
    policies, selected = defaultdict(set), {}
    for pos, read in src.trace("numbers"):
        if read.reason in ("subtract", "wrappedMagnitude"):
            while src.text[pos] in "({" or src.text[pos].isspace():
                pos += 1
            policies[pos, *read.first[:2]].add(read.reason)
        elif read.reason == "digit":
            _, use = observed_instance(src, *read.first[:2])
            selected[pos, (use, "true" if read.ty == "1" else "false")] = read.ty
    for pos, ((file, line), (member, n)) in src.trace("cell_integer"):
        caller, instance = observed_instance(src, file, line, pos)
        # A signed endpoint in a word context refused or trapped when
        # checked. Under wrapping it yielded the two's complement encoding.
        policy = policies.get((pos, file, line), ())
        if n.startswith("-") and "subtract" in policy:
            n = str((1 << 64) + int(n)) if "wrappedMagnitude" in policy else f"i64({n})"
        aliases = {key + member[len(v):] for key, v in caller.items() if member.startswith(v + ".")}
        for name in aliases | {member}:
            selected[pos, (instance, name)] = n
    return columns.integer_operands(src, selected, instance_arguments)


def materialize_rows(files):
    """An inner selector can add a column to the row that supplied its inputs."""
    pending = []
    for src in files.values():
        tables, _ = src.caller_rows
        for form in src.column_inputs:
            selector = src.tokens[form["selector"]]
            if uses := tables.get(selector):
                depth = max(len(scope.rows) for _, scope, _ in uses)
                pending.append(((depth, form["first"]), src, form, selector, uses))
    for _, src, form, selector, uses in sorted(pending, key=lambda item: item[0], reverse=True):
        edited = src.static_lists.pop(selector.start, None)
        if edited is None and selector.start not in src.varying_selectors:
            continue
        last = form["first"] - 1
        if src.tokens[last].text == "=>":
            last -= 1
        end = src.tokens[last].end
        if name := _table_input(src, selector, uses, end, form):
            src.input_patterns.add(selector.start)
            src.replace(selector.start, end, name)


def _argument_minus(src, read, subtract):
    """An inner -N can map both ends to the same substituted name."""
    if read.reason not in ("value", "subtract") or not (area := src.argument_span(read.first, read.last)):
        return False
    arg, (start, end) = area
    term = arg.text[start:end]
    if not re.fullmatch(r"-\s*(?:0[xX][\da-fA-F_]+|\d[\d_]*)", term):
        return False
    if read.first in subtract:
        arg.replace(start, end, f"word(0 - {term[1:].lstrip()})")
    elif read.ty == "i64":
        arg.replace(start, end, f"i64({term})")
    else:
        return False
    return True


def _literal_inputs(src, literals, overrides, widths):
    """Keep the original syntax for other reads, including Boolean tests."""
    if not literals:
        return ()
    uses = {src.position(span[0])[0]: set() for span, _, _ in literals}
    for file, rows in src.origins.items():
        for line, (owner, row, *_) in enumerate(rows, 1):
            if owner == str(src.path) and row in uses:
                uses[row].add(observed_instance(src, file, line)[1])
    shifts = {a: types for ((a, _), kind), types in widths.items() if kind == "input"}
    requests = {}
    for role, values in literals.items():
        span, formal, _ = role
        start = span[0]
        types = shifts.get(start, {}) | overrides[span, "value"]
        for use in uses[src.position(start)[0]] - values.keys():
            actual = dict(use.bindings).get(formal)
            if actual is None:
                continue
            # Copy a grouped argument with its own nested rewrites. A
            # computed predicate that widened this operation needs a word.
            carriers = types.get(use, set())
            if actual.startswith("(") or "word" in carriers:
                carrier = next(iter(carriers)) if len(carriers) == 1 else None
                actual = _Encoding(formal, actual, "", carrier)
            values[use] = {actual}
        requests[role] = start, "integer_operand", values
    selected = instance_arguments(src, requests)
    for (span, _, minus), name in selected.items():
        src.replace(*span, f"(0 - {name})" if minus else name)
    return [span for span, _, _ in selected]


def _observations(src, events, raw, cells):
    word_arms = {r.first for _, r in events if r.reason == "arm" and r.ty == "word"}
    needed = {pos for pos, r in events if r.reason == "value" or (r.reason == "choice" and r.first in word_arms)}
    subtract = {read.first for _, read in events if read.reason == "subtract"}
    peers = {start for start, read in events if read.reason == "peerSlot"}
    tests = {read.first for start, read in events if read.reason == "testSubject" and start in peers}
    for start, read in events:
        ty, reason, _, last, rows = read
        # A word test against a fitting literal also works in the place's
        # own domain. Promoting every row can erase a signed comparison.
        if reason == "testSubject":
            continue
        if reason == "value" and ty == "word" and read.first in tests:
            continue
        # A signed peer matters only if another instance needs a conversion.
        if reason == "peer" and start not in needed:
            continue
        if reason == "choice" and read.first not in word_arms:
            # Draft layout turned inline choices into two separate assignments.
            before = src.text[src.text.rfind("\n", 0, start) + 1:start]
            if not re.search(r"=>?\s*if\b.*\b(?:then|else)\s*$", before):
                continue
        folded = reason in _LITERALS or reason in ("literal", "negated", "offset", "amount")
        if last is None:
            if not folded and reason not in _ADVISORY:
                src.review(start, f"insert an explicit {ty} conversion in the generated expression")
            continue
        filename, line, col = last
        source = src.files.get(Path(filename), src)
        caller, key = observed_instance(source, source.locate(filename), line, rows=rows)
        file, line, col = source.authored(filename, line, col)
        if folded and (file != src.path or src.offset(line, col) not in raw):
            continue
        if file != src.path or src.offset(line, col) <= start:
            if file == src.path and src.offset(line, col) == start and _argument_minus(src, read, subtract):
                continue
            # Both ends of an operand inside substituted syntax can map
            # to the same formal. Its type alone requests no conversion.
            if reason not in _ADVISORY:
                src.review(start, f"locate the operand that needs conversion to {ty} before expansion")
            continue
        span = start, src.offset(line, col)
        if (start, ty, reason) in cells:
            operand = cells[start, ty, reason]
            if operand is None or re.sub(r"[(){}\s]", "", src.text[start:span[1]]) == operand:
                continue
        yield span, ty, reason, caller, key
    # Both ends of an expanded choice can point to a single formal.
    # Use its argument tokens and the draft width at this invocation.
    choices = [(span, r, observed_instance(provider, *r.first[:2], pos, r.rows)[1])
               for span, r, provider, pos in src.trace("choice_inputs")]
    arms = {(r.first, r.last, use): r.ty for _, r, use in choices if r.reason == "arm"}
    for span, read, key in choices:
        ty, reason = read.ty, read.reason
        if reason == "naturalBound" and (arm := arms[read.first, read.last, key]) != "word":
            ty, reason = arm, "value"
        yield span, ty, "value" if reason == "choice" else reason, {}, key


def skipped_receivers(files):
    """Let an imported fragment use the caller's method in a skipped arm."""
    for caller in files.values():
        file = str(caller.path)
        for worker, method, reads, unambiguous in caller.skipped_methods():
            owner = worker.removesuffix("_" + method)
            for line, col, rows in reads:
                path, row, place = caller.authored(file, line, col, dedented=False)
                if path == caller.path and unambiguous:
                    caller.method_imports[worker, method] = owner, method
                elif path in files:
                    src = files[path]
                    pos = src.offset(row, place)
                    _, use = observed_instance(caller, file, line, rows=rows)
                    src.receiver_targets.setdefault(pos, {})[method, worker] = file, owner
                    src.skipped_workers[pos][use] = caller, worker


def _worker_names(src, sites):
    """Include calls to ordinary workers sharing a site that needs specialization."""
    workers = defaultdict(dict, src.skipped_workers)
    for caller in src.files.values():
        file = str(caller.path)
        targets = chain(caller.trace("worker_target"), caller.trace("application_target"))
        for line, (column, (name, rows)) in targets:
            path, row, col = src.authored(file, line, column, argument=True)
            if path == src.path and (pos := src.offset(row, col)) in sites:
                _, key = observed_instance(src, file, line, pos, rows)
                workers[pos][key] = caller, name
    return workers


def _alias_bindings(src):
    """Retain lexical result arguments that differed from the checked specialization."""
    # An invoke gives the fresh slot's name at the call site. Expression
    # assignments give the number of lexical results at each written name.
    bindings = src.trace("alias_binding")
    if not bindings:
        return
    # A supplied output can belong to the caller of an imported fragment.
    # Its declaration is outside the branch in that caller's source file.
    shared = defaultdict(list)
    for caller in src.files.values():
        for owner, place in caller.trace("assignments"):
            if place["shared"]:
                file, (line, _) = place["site"]
                shared[caller.locate(file), line, place["name"]].append((caller, owner, place))
    declarations = defaultdict(list)
    hints = defaultdict(lambda: defaultdict(set))
    for pos, ((file, line), ty, slot, rows) in bindings:
        file = src.locate(file)
        _, use = observed_instance(src, file, line, pos, rows)
        name = result_slot(src, (file, line), slot)
        target = src, pos, name
        if places := shared.get((file, line, slot)):
            if name.startswith("{"):
                # A forwarded role is declared in its caller, whose static
                # row must supply the type of the shared slot.
                caller, owner, _ = places[0]
                while use.parent:
                    use = use.parent
                target = caller, owner, slot
            declarations[target].extend(place for _, _, place in places)
        hints[target][use].add(ty)
    tuples = defaultdict(dict)
    vacant = defaultdict(list)
    for key, variants in hints.items():
        home, pos, slot = key
        target = NAME.match(home.text, pos)
        if not slot:
            # The ordinary assignment pass declares draft procedure-wide slots.
            src.tuple_vacancies.add((src.position(pos)[0], target[0]))
            continue
        ty = shared_value(home, variants)
        if ty is None:
            values = {u: {v if v.isidentifier() else f"`{v}`" for v in vs} for u, vs in variants.items()}
            ty = instance_arguments(home, {pos: (pos, "operand_type", values)}, unused="_").get(pos)
        if not ty:
            continue
        if key in declarations:
            for place in declarations[key]:
                place["type"] = ty
        elif isinstance(slot, str):
            vacant[pos].append(f"{slot}:{ty}")
        elif slot == 1:
            src.replace(target.end(), target.end(), ":" + ty)
        else:
            eq = src.text.index(":=", target.end())
            tuples[eq][pos] = f"{target[0]}:{ty}"
    for eq, group in tuples.items():
        vacant[min(group)].extend(group[p] for p in sorted(group))
        src.replace(eq, eq + 2, "=")
    for pos, slots in vacant.items():
        start = src.text.rfind("\n", 0, pos) + 1
        pad = src.text[start:pos]
        if pad.strip():
            pad = expand_arm(src, src.tokens, src.token_index[pos], pad)
            if pad.strip():
                pad = pad[:len(pad) - len(pad.lstrip())]
                if any(start <= t < pos for t, _ in src.trace("inline_statement")):
                    pad += "  "
        src.replace(pos, pos, "let " + ", ".join(slots) + "\n" + pad, order=-1)


_TYPE_START = re.compile(r"\s*<")
_CALL = re.compile(r"(?:(?:isolated|permit\s*\[[^]]*\])\s+)?(?:invoke\s+|edit\.call[\s(]+)?"
                   rf"({NAME.pattern}(?:\.{NAME.pattern})*)(?=[\s,(<])")


def _call_sites(src, calls):
    """Locate the written name when a draft worker or its arguments are supplied."""
    sites = {}
    for start in calls | src.receiver_targets:
        target = _CALL.match(src.text, start)
        if not target:
            if start in calls:
                src.review(start, "write the draft call's type arguments before expanding the alias")
            continue
        head, end = target.span(1)
        supplied = False
        if start in src.receiver_targets:
            member = target[1].rsplit(".", 1)[-1]
            head = end - len(member)
            supplied = src.supplied_method(start, head, member)
        if supplied or start in calls:
            sites[start] = head, end, supplied
    return sites


def _select_worker(src, start, head, end, names, samples):
    """Pass the whole worker name when selection or arity varies by caller."""
    pins = {use: "<" + ",".join(args) + ">" for use, args, pin in samples if pin}
    receiver = src.receiver_targets.get(start, {})
    direct = start in src.physical_receivers or start in src.direct_receivers
    explicit = _TYPE_START.match(src.text, end)
    protocols = {target: (owner, method) for (method, target), (_, owner)
                 in receiver.items() if owner}
    variants = {}
    for use, (caller, name) in names.items():
        base = name.partition("<")[0]
        root, _, tag = base.rpartition(".")
        if receiver and root and tag in caller.case_tags(root):
            variants[use] = {tag}
            continue
        owner, method = protocols.get(base, (base, None))
        caller.worker_imports.add(owner)
        label = base
        if receiver and not direct:
            if base in src.case_receivers.get(start, ()):
                label = fresh_alias(caller, base + "_method", src.case_receivers[start])
            if method:
                caller.method_imports[base, label] = owner, method
            else:
                caller.selected_methods.add(base if base == label else f"{base} as {label}")
        # Type arguments written at the call already follow the replacement.
        args = "" if explicit else name[len(base):] + pins.get(use, "")
        caller.worker_imports.update(type_names(args))
        target = f"{owner}.{method}" if direct and method else label
        variants[use] = {f"`{target}{args}`"}
    role = "selected_worker" if start in src.direct_receivers else "worker"
    request = {start: (start, role, variants)}
    local = shared_value(src, variants) if receiver and not any(u.site for u in variants) else None
    if worker := local or instance_arguments(src, request, caller_scope=bool(receiver), unused="_").get(start):
        if receiver:
            src.supplied_methods[start] = src.text[head:end]
            src.input_patterns.add(head)
            worker = worker[1:-1] if worker.startswith("`") else "{" + worker + "}"
        src.bound_names.pop((head, end), None)
        src.replace(head, end, worker)


def _parameterize_alias(src, header, k, sites, params):
    """One alias can select a generic record and a scalar in different rows."""
    arities = {n for _, n in sites}
    forms = {n: "<" + ",".join(params[:n]) + ">" if n else "" for n in arities}
    start, split, end = header[0].start, products.name_end(header[k+1:]), header[-1].end
    if len(forms) == 1:
        args, = forms.values()
        src.replace(split, split, args)
        src.replace(end, end, args)
        return

    choices = defaultdict(set)
    for use, n in sites:
        choices[use].add(str(n))
    request = {start: (start, "type_arity", choices)}
    if arity := instance_arguments(src, request, unused="0").get(start):
        pad = " " * (header[0].column - 1)

        def branches(render):
            head, target = render(start, split), render(split, end)
            return ("\n" + pad).join(f"static if {arity} == {n}\n{pad}  {head}{args}{target}{args}"
                                     for n, args in sorted(forms.items()))

        src.replace(start, end, branches)


def _arity(head):
    return head.count(",") + 1 if "<" in head else 0


def _inactive_alias(src, row, sites):
    """A static branch may skip the declaration but still bind its target."""
    pos = next((t.start for marker, t in pairwise(row) if marker.text == "="), None)
    if pos is None:
        return
    raw = src.text[pos:row[-1].end]
    template = src.path, src.template_lines.get(row[0].line)
    local = src.bindings["typeHeads"].get(raw)
    captures = {}
    observed = {(u.site, u.bindings) for u, _ in sites}
    for site, inputs in sorted(src.template_calls[template] - observed):
        caller = src.files[site[0]]
        bound, name = expand_name(raw, dict(inputs))
        head = caller.bindings["typeHeads"].get(name, local)
        if head:
            use = _Instance(site, inputs)
            sites.append((use, _arity(head)))
            if not observed and not bound and not local:
                captures[use] = {name}
    if captures:
        request = {pos: (pos, "choice_type", captures)}
        if name := instance_arguments(src, request, unused=raw).get(pos):
            src.replace(pos, row[-1].end, name)
    if not sites and local:
        sites.append((None, _arity(local)))


def _private_parameters(src):
    """Forward the generic parameters implicit in draft private type abbreviations."""
    if src.braced or (not src.private_types and "private" not in src.text):
        return
    aliases = [(r, k, body) for r, k, body in src.declarations(("type",))
               if r[0].text == "private"]
    nested = {r[0].line for r, _, _ in aliases if r[0].column > 1}
    uses = defaultdict(list)
    for term, caller, target, index in declaration_types(src, aliases, src.files.values()):
        head = caller.bindings["typeHeads"].get(target, "")
        use = observed_instance(src, str(caller.path), index)[1] if term.line in nested else None
        uses[term.line].append((use, _arity(head)))
    for row, _, _ in aliases:
        if row[0].line in nested:
            _inactive_alias(src, row, uses[row[0].line])
    arity = max((n for sites in uses.values() for _, n in sites), default=0)
    if not arity:
        return
    # Provider parameter names can coincide with this family's inputs.
    taken = src.spellings | src.selected_types.keys()
    params = [fresh(taken, "T") for _ in range(arity)]

    for row, k, _ in aliases:
        sites = uses[row[0].line]
        if any(n for _, n in sites):
            _parameterize_alias(src, row, k, sites, params)


def type_arguments(src):
    """Keep the selected worker and erased type parameters at every expansion."""
    _private_parameters(src)
    calls = defaultdict(list)
    for start, (site, (args, (pin, (producer, rows)))) in src.trace("type_arguments"):
        calls[start].append((site, args, pin or (producer and start in src.receiver_targets), rows, producer))
    calls = {pos: uses for pos, uses in calls.items() if any(pin for _, _, pin, _, _ in uses)}
    sites = _call_sites(src, calls)
    # Specializations can add columns to rows supplied by a caller.
    members = (head for head, _, supplied in sites.values() if supplied)
    src.caller_rows = _caller_rows(src, members)
    if not sites:
        return
    workers = _worker_names(src, sites)
    for start, (head, end, supplied) in sites.items():
        names = workers[start]
        inferred, chosen = defaultdict(list), defaultdict(list)
        pinned = set()
        for (file, line), args, pin, rows, producer in calls.get(start, ()):
            _, key = observed_instance(src, src.locate(file), line, start, rows)
            (chosen if producer else inferred)[key].append(tuple(args))
            if pin:
                pinned.add(key)
        # An array can request a typed peer after erasing aliases. Use the
        # producer's checked arguments for that expansion when available.
        samples = [(key, args, key in pinned) for key, variants in (inferred | chosen).items()
                   for args in variants]
        types = {args for _, args, _ in samples}
        shared = len({len(args) for args in types}) == 1 and names.keys() <= {use for use, _, _ in samples}
        parameters = defaultdict(lambda: defaultdict(set))
        for use, args, _ in samples:
            for i, ty in enumerate(args):
                parameters[i][use].add(ty)
        values = {i: shared_value(src, variants) for i, variants in parameters.items()}
        compound = any(values[i] is None and not ty.isidentifier()
                       for args in types for i, ty in enumerate(args))
        if supplied or not shared or compound:
            _select_worker(src, start, head, end, names, samples)
            continue
        requests = {i: (start, "operand_type", parameters[i]) for i, ty in values.items() if ty is None}
        values.update(instance_arguments(src, requests, unused="_"))
        if all(values.values()):
            args = ",".join(values.values())
            src.worker_imports.update(type_names(args))
            src.replace(end, end, "<" + args + ">")


def rewrite(src):
    _worker_modes(src)
    _inner_operands(src)
    _alias_bindings(src)
    _shared_results(src)
    casts = {}
    offsets, amounts = set(), {}
    events = src.trace("numbers")
    raw = _properties(src) if events or src.trace("choice_inputs") else {}
    widths, overrides = defaultdict(dict), defaultdict(dict)
    bounds = set(_static_bounds(src))
    naturals, operands = defaultdict(dict), defaultdict(dict)
    wrapping, checked = defaultdict(set), defaultdict(set)
    for span in bounds:
        widths[span, "value"][_Instance(None, ())] = {"word"}
    predicates, receivers = set(), {}
    negative, word_negations = set(), {}
    inputs = defaultdict(dict)
    arms = {}
    for span, ty, reason, caller, key in _observations(src, events, raw, _selected_cells(src)):
        start, end = span
        if reason in ("digit", "subtract") and key.site:
            expr = re.sub(r"[(){}\s]", "", src.text[start:end])
            formal = expr.removeprefix("-") if reason == "digit" else expr
            if formal in dict(key.bindings):
                value = ty if reason == "digit" else f"word(0 - {ty})"
                inputs[span, formal, expr != formal][key] = {value}
                continue
        if reason == "subtract":
            # A folded endpoint already has its signed or wrapping conversion.
            if end not in raw and (minus := re.match(r"[\s(]*-", src.text[start:end])):
                word_negations[span] = start + minus.end() - 1
            continue
        if reason in ("magnitude", "wrappedMagnitude"):
            operands[span].setdefault(key, set()).add("-" + ty)
            expr = src.text[start:end]
            if not _BOUND.search(expr) or not re.match(r"[\s(]*-", expr):
                policy = wrapping if reason == "wrappedMagnitude" else checked
                policy[span].add(key)
            continue
        if reason == "naturalBound":
            naturals[span].setdefault(key, set()).add(ty)
            ty, reason = "word", "bound"
        if reason == "peerSlot" and key.site is None and not key.bindings:
            continue
        if reason in ("bound", "materialized", "peerSlot"):
            if reason == "bound":
                if not _BOUND.search(src.text[start:end]):
                    continue
                bounds.add(span)
            widths[span, "value"].setdefault(key, set()).add(ty)
            continue
        if reason in ("bitInput", "receiver"):
            receivers.setdefault(span, {}).setdefault(key, set()).add(ty)
            if reason == "bitInput":
                predicates.add(span)
            continue
        if reason in _SLOTS:
            if reason == "shiftSlot":
                widths[span, "input"].setdefault(key, set()).add(ty)
                continue
            widths[span, "value"].setdefault(key, set()).add("word")
            if reason in ("predicate", "storedBits"):
                ty = _encoding(src.text[start:end], caller, reason == "predicate")
                if ty is None:
                    continue
            reason = "amount"
        if reason in ("arm", "offset", "amount"):
            observations = arms if reason == "arm" else amounts
            observations.setdefault(span, {}).setdefault(key, set()).add(ty)
            if reason == "offset":
                offsets.add(span)
            continue
        if reason == "digit":
            text = src.text[start:end].strip("() \t\r\n")
            spelling = "true" if ty == "1" else "false"
            if text.removeprefix("-").strip("() \t\r\n") == spelling:
                # Unary minus checked the subtraction in the receiving type.
                src.replace(*span, f"(0 - {ty})" if text.startswith("-") else ty)
            else:
                src.review(start, f"write the numeric operand {ty} before expansion")
            continue
        if reason == "negated":
            expr = src.text[start:end]
            if not _BOUND.search(expr) or re.match(r"[\s(]*-", expr):
                negative.add(span)
        suffix = ".from_bits" if reason == "representation" else ""
        role = span, "input" if reason in ("shift", "intermediate") else "value"
        overrides[role].setdefault(key, set()).add(ty + suffix)
        aliases = {key + suffix for key, value in caller.items() if value == ty}
        if reason == "literal":
            # A conversion may itself have supplied the observed slot.
            prefix = src.text[src.text.rfind("\n", 0, start) + 1:start]
            ctor = re.search(r"([\w.]+)\s*\(\s*$", prefix)
            if ctor and ctor[1] in aliases | {ty} and src.text[end:].lstrip().startswith(")"):
                continue
        types, common = casts.setdefault(role, (set(), aliases))
        types.add(ty + suffix)
        common.intersection_update(aliases)

    for span in _literal_inputs(src, inputs, overrides, widths):
        casts.pop((span, "value"), None)
    requests = {}
    subtractions = set()
    for span in sorted(predicates):
        if not any(a <= span[0] < span[1] <= b for a, b in offsets):
            casts[span, "value"] = {"word"}, set()
            widths[span, "value"] = receivers[span]
    for span in sorted(offsets):
        casts.pop((span, "value"), None)
        instances = amounts[span]
        if (value := _fixed_value(src, raw, span, instances)) is not None:
            src.replace(*span, value)
        else:
            requests[span, "value"] = span[0], "integer_offset", instances
    for role in sorted(widths.keys() | overrides.keys()):
        span, kind = role
        inner = kind == "input"
        if not inner and span in offsets:
            continue
        instances = widths[role] | overrides[role]
        if not inner:
            # Identical fragment inputs can run under both policies.
            # A signed literal lets each invocation keep its subtraction.
            if any("word" in instances[key] for key in wrapping.get(span, set()) & checked.get(span, set())):
                subtractions.add(span)
                del wrapping[span]
            instances = _bound_carriers(instances, wrapping.get(span))
        types = set().union(*instances.values())
        if not inner and span in bounds:
            if "word.from_bits" in types:
                casts[role] = types, set()
            else:
                casts.setdefault(role, (types, set()))
        if role not in casts:
            continue
        if (len(types) == 1 or len(instances) > 1) and shared_value(src, instances) is None:
            requests[role] = span[0], "operand_type", instances
        if not inner and span in negative and span in operands:
            signed = any(t.startswith("-(-") for ts in operands[span].values() for t in ts)
            if signed or ("word" in types and len(types) > 1):
                subtractions.add(span)
    for span, instances in arms.items():
        types = set().union(*instances.values())
        if (span, "value") in casts and len(types) > 1:
            instances = instances | {u: vs for u, vs in overrides[span, "value"].items()
                                     if any(v.endswith(".from_bits") for v in vs)}
            requests[span, "value"] = span[0], "choice_type", _bound_carriers(instances, wrapping.get(span))
            if span in negative:
                subtractions.add(span)
    literals = {}
    for span in sorted(subtractions):
        # In one expansion -T.min can be an immediate. Another can
        # subtract a signed minimum and refuse before using the result.
        # A resolved negative bound and its magnitude share one source span.
        if span in word_negations:
            literals[span, "operand"] = f"i64({src.text[span[0]:span[1]]})"
            continue
        instances = naturals[span] | operands[span]
        if (value := _fixed_value(src, raw, span, instances)) is not None:
            literals[span, "operand"] = value
        else:
            requests[span, "operand"] = span[0], "integer_operand", instances
        for inner in bounds:
            if span != inner and span[0] <= inner[0] < inner[1] <= span[1]:
                casts.pop((inner, "value"), None)
                requests.pop((inner, "value"), None)
    selected = literals | instance_arguments(src, requests)
    for span in offsets:
        if (span, "value") in selected:
            src.replace(*span, selected[span, "value"])
    for (a, b), pos in word_negations.items():
        if ((a, b), "operand") in selected:
            continue
        src.replace(pos, pos + 1, "0 -" if src.text[pos+1].isspace() else "0 - ")
        if pos == a and ((a, b), "value") not in casts and (src.text[a-1:a], src.text[b:b+1]) != ("(", ")"):
            src.replace(a, b, lambda render, a=a, b=b: "(" + render(a, b) + ")")
    for role, (types, aliases) in casts.items():
        span, kind = role
        start, end = span
        # A bare shift with a word count needs no draft cast. Its narrower
        # instances must use the template parameter even if all report u32.
        if role in selected:
            ty = selected[role]
        elif len(aliases) == 1 and types != {"word"}:
            ty, = aliases
        elif len(types) == 1:
            ty, = types
        else:
            src.review(start, "use a type parameter for " + ", ".join(sorted(types)))
            continue
        if (span, "operand") in selected:
            src.replace(*span, f"{ty}({selected[span, 'operand']})")
            continue
        if span in bounds and src.text[start:end].strip("() ") in {ty + ".min", ty + ".max"}:
            continue
        if span in bounds and ty == "word.from_bits":
            src.replace(*span, lambda render, a=start, b=end: render(a, b) + ".bits")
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
            if match := _BOUND.search(src.text[start:end]):
                a, b = start + match.start(1), start + match.end(1)
                src.replace(a, b, lambda render, a=a, b=b: render(a, b) + ".bits")
        # A surrounding conversion consumes the expression at its original width.
        src.replace(start, end, lambda render, a=start, b=end, t=ty, neg=negated: _cast(t, render(a, b), neg),
                    order=-1 if span in predicates else int(kind == "input"))
