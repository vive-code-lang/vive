"""Read source decisions from the draft compiler and locate them before expansion."""
from bisect import bisect_left
from collections import defaultdict, deque
from functools import cached_property
from itertools import pairwise, takewhile
import json
import os
from pathlib import Path
import subprocess
from typing import NamedTuple

from . import columns, products, scoped_codes, substitutions
from .assignments import relocate, result_slot
from .edits import Source
from .project import SDK
from .templates import NAME


class Token(NamedTuple):
    text: str
    start: int
    end: int
    line: int
    column: int


class Worker(NamedTuple):
    site: tuple[str, int]
    target: str
    name: str
    formals: list[str]


class Operand(NamedTuple):
    ty: str
    reason: str
    first: tuple[str, int, int]
    last: tuple[str, int, int] | None
    rows: list


class Rejected(ValueError):
    """The draft compiler could not admit this input."""


def bound_events(events):
    """Map only retained header reads through the final expansion.

    readProviders and bindStatements visit the same logical drafts in
    order. A bare statement fragment can make the binder reread a header
    against a different expansion. Source paths may repeat.
    """
    headers, chunks = deque(), [[]]
    for event in events:
        if event[0] != "header_read":
            chunks[-1].append(event)
        elif event[1] == "begin":
            chunks.append([])
            headers.append(chunks[-1])
        elif event[1] == "end":
            chunks.append([])
        elif event[1] == "replace":
            headers.popleft().clear()
        else:
            headers.popleft()
    return [event for chunk in chunks for event in chunk]


def _run(draft, tool, *args, cwd=None, request=None):
    exe = draft / "core/.lake/build/bin" / tool
    result = subprocess.run([exe, *args], cwd=cwd, text=True, capture_output=True,
                            input=request, env={**os.environ, "VIVE_LIBRARY_ROOT": str(draft)})
    prefix = "VIVE491 "
    if result.returncode:
        errors = (s for s in result.stderr.removesuffix("\n").split("\n") if not s.startswith(prefix))
        raise Rejected("\n".join(errors) or result.stdout.strip() or
                       f"{exe} exited with status {result.returncode}")
    # Signature and syntax requests use only the JSON response.
    lines = result.stderr.split("\n") if tool == "observe491" else ()
    traces = (json.loads(s[len(prefix):]) for s in lines if s.startswith(prefix))
    return json.loads(result.stdout), bound_events(traces)


class Draft(Source):
    worker_roles = cached_property(substitutions.worker_roles)
    member_inputs = cached_property(substitutions.member_inputs)
    row_codes = cached_property(substitutions.row_codes)

    @cached_property
    def skipped_lines(self):
        """A guard can enter on just one iteration of a static loop."""
        arms = self.trace("guard_lines")
        entered = {head for head, lines in arms if lines is None}
        return {line for head, lines in arms if head not in entered for line in lines}

    @cached_property
    def caller_labels(self):
        # Without a selecting row, each caller supplies the worker label.
        choices, _ = self.member_inputs
        return {pos for pos, (_, (rows, _)) in self.trace("worker_label")
                if not rows and choices.get(pos) == {False, True}}

    def unquoted_names(self):
        return {name.strip("`") for name in self.spellings}

    @cached_property
    def template_private(self):
        return dict(self.trace("template_private"))

    def token_at(self, offset):
        if (i := self.token_index.get(offset)) is not None:
            return self.tokens[i]

    def index_at(self, offset):
        """Find the first authored token starting at or after the offset."""
        if (i := self.token_index.get(offset)) is not None:
            return i
        return bisect_left(self.tokens, offset, key=lambda t: t.start)

    def case_tags(self, name):
        return self.bindings["caseTags"].get(name, self.package_types.get(name, ()))

    @cached_property
    def forwarded_places(self):
        places = {}
        for at, (kind, roles) in self.trace("forwarding"):
            if kind in ("scope", "frame"):
                for name, value in roles:
                    places.setdefault((at, name), set()).add(name if value is None else value)
        return places

    @cached_property
    def order_labels(self):
        return {at for at, _ in self.trace("order_label")}

    @cached_property
    def worker_call_sites(self):
        return self.worker_windows.keys()

    @cached_property
    def separate_windows(self):
        return {at: plan for at, plan in self.worker_windows.items() if plan}

    @cached_property
    def receiver_prefixes(self):
        """Checked label ranges and defaults before each positional operand."""
        prefixes = {}
        for at, (site, rows, colon, values) in self.trace("receiver_defaults"):
            end = at
            if colon:
                file, line, column = colon
                if file != self.path:
                    self.review(at, "write the receiver's inputs in declaration order")
                    continue
                end = self.offset(line, column) + 1
                while self.text[end] in " \t":
                    end += 1
            _, uses = prefixes.setdefault(at, (end, []))
            previous = self.tokens[self.index_at(at) - 1]
            separator = ", " if previous.text in ("(", ",") else " "
            uses.append((site, rows, "".join(str(v) + separator for v in values)))
        return prefixes

    @cached_property
    def direct_receivers(self):
        # A field copy must happen before a later operand can edit its owner.
        uses, lexical = defaultdict(list), set()
        for pos, (site, (_, rows, local, mode, order)) in self.trace("worker_access"):
            if pos not in self.receiver_targets:
                continue
            if local:
                lexical.add(pos)
            copies = ()
            if order and not order["late"] and not order["tested"]:
                copies = tuple(i for i, (kind, _) in enumerate(order["inputs"]) if kind == "snapshot")
            # A full invoke gets its access modes from the frame.
            uses[pos].append((site, rows, ("" if pos in self.physical_receivers else mode, copies)))
        return {i: roles for i, roles in uses.items()
                if i in lexical or any(copies for _, _, (_, copies) in roles)}

    def supplied_method(self, start, head, spelling):
        if not (targets := self.receiver_targets.get(start)):
            return False
        # A fragment's explicit call uses the worker selected by its caller.
        if start in self.direct_receivers:
            header = self.template_lines.get(self.position(start)[0])
            if header and any(t.text == "fragment" for t in self.rows[header][:2]):
                return True
        # A template input can have the same name as its checked worker.
        choices, _ = self.member_inputs
        return (len(targets) > 1 or start in self.case_receivers or start in self.skipped_workers or
                "{" in spelling or True in choices.get(head, ()) or
                any(origin not in self.sources and Path(origin) in self.files for origin, _ in targets.values()))

    def declarations(self, kinds=products.PRODUCTS):
        if self._declarations is None:
            self._declarations = list(products.scan(self))
        return (decl for kind, decl in self._declarations if kind in kinds)

    @cached_property
    def data_lines(self):
        return {cells[0].line for _, _, body in self.declarations({"table", "frame"})
                for cells in body}

    @cached_property
    def method_lines(self):
        """A statement in a worker body can also start with 'method'."""
        return {row[0].line for row, _, _ in self.declarations({"method"})}

    def call_positions(self, line):
        """Visit the call's tokens and continue across a parenthesized operand list."""
        start = self.index_at(self.offset(line))
        depth = 0
        for i in range(start, len(self.tokens)):
            t = self.tokens[i]
            if t.line > line and not depth:
                break
            line = t.line
            depth = max(0, depth + (t.text == "(") - (t.text == ")"))
            yield i, depth

    @cached_property
    def frame_masks(self):
        """Declared states stay on the header, including on a braced call's line."""
        from . import braced, signatures

        if self.braced:
            physical = {pos for pos, header in self.trace("signatures") if header[-1]}
            heads = (takewhile(lambda t: t.text != "{", ts) for ts in braced.declarations(self.tokens)
                     if any(t.start in physical for t in ts[:3]))
        else:
            heads = (h.tokens for h in signatures.headers(self))
        return {m: t for head in heads for m, t in pairwise(head) if m.text == "%"}

    @cached_property
    def skipped_calls(self):
        """Calls for which no selected worker emitted an instruction."""
        if self.braced:
            return []
        heads = dict(self.trace("inactive_worker"))
        calls = []
        for header, k, body in self.declarations({"proc", "fn", "fragment"}):
            for row in body:
                if f"{self.path}:{row[0].line}" in self.emitted:
                    continue
                if head := heads.get(row[0].line):
                    labeled, words = head
                    if labeled:
                        end = products.name_end(row)
                        row = [t for t in row if t.start >= end]
                    end = products.name_end(row)
                    row = [row[0]._replace(text=words[0], end=end), *(t for t in row if t.start >= end)]
                elif len(row) > 2 and row[1].text == ":":
                    row = row[2:]
                if row[0].text in {"if", "while"}:
                    i = 2 if len(row) > 1 and row[1].text == "!" else 1
                    if len(row) > i + 1 and row[i].text == "try":
                        row = row[i+1:]
                site = (row[0].line, row[0].column)
                if header[k].text == "fn" and site in self.worker_choices:
                    explicit = self.worker_choices[site]
                    if explicit is None:
                        self.review(row[0].start, "select this statement to resolve its shorthand worker call")
                        continue
                    row = row[bisect_left(row, tuple(explicit), key=lambda t: (t.line, t.column)):]
                if len(row) < 2 or not (NAME.match(row[1].text) or row[1].text in {".", "{"}):
                    continue
                op = row[0].text.partition(".")[0]
                if op in {"call", "tail", "fork", "parallel", "dispatch", "invoke"} or (
                        op == "match" and row[1].text == "call"):
                    if op == "parallel":
                        row = [row[0], *(self.tokens[i] for i, _ in self.call_positions(row[0].line)
                                         if self.tokens[i].start >= row[0].end)]
                    calls.append((header[0].line, row))
        return calls

    def skipped_methods(self):
        """Keep an implicit selector when checked receiver types agree on the member."""
        reads = self.trace("skipped_member")
        if not reads:
            return
        bound = {(ty, method): target for ty, (method, target) in self.bindings["boundMethods"]}
        slots = defaultdict(set)
        for proc in self.procedures:
            if proc["origin"] == str(self.path):
                for slot in (*proc["args"], *proc["locals"]):
                    slots[proc["sourceName"].partition("<")[0], slot["name"]].add(slot["type"])
        owners = {line: owner for owner, lines in self.trace("static_owners") for line in lines}
        known = {s["name"] for s in self.signatures}
        selected, sites = defaultdict(set), defaultdict(list)
        for _, (name, target, *_) in self.trace("methods"):
            selected[name.partition("<")[0]].add(target.partition("<")[0])
        for line, (col, (key, (receiver, rows))) in reads:
            if key in known or not (types := slots.get((owners.get(line), receiver))):
                continue
            method = key.removeprefix(receiver + "_")
            choices = {bound.get((ty, method)) for ty in types}
            if len(choices) == 1 and (target := choices.pop()):
                selected[method].add(target)
                sites[target, method].append((line, col, rows))
        for (target, method), positions in sites.items():
            yield target, method, positions, len(selected[method]) == 1

    @cached_property
    def physical_receivers(self):
        return {i for i, kind in self.trace("calls") if kind == "receiver"}

    def __init__(self, path: Path, sdk: SDK, report: dict):
        super().__init__(path, path.read_bytes().decode())
        self.draft = sdk.root
        self.sdk = sdk
        self.files = {self.path: self}
        self.braced = report["braced"]
        self.embedded = report["embedded"]
        self.inherited = report.get("inherited", {})
        self.libraries = self.inherited.get(str(self.path), [])
        self.provider_plans = report.get("providerPlans", {})
        self._migration = report.get("migration")
        self.imports = report["imports"]
        self.qualified_symbols = {r["alias"] + "." + name: symbol for r in self.imports if r["alias"]
                                  for symbol, name in report["moduleSymbols"].get(r["path"], {}).items()}
        self.labels = dict(report["labels"])
        self._paths = {}
        self.value_modules = {label.removesuffix(".vive").replace("/", "."): "std." + module.stem
                              for label, file in self.labels.items()
                              if (module := sdk.origin(Path(file))).parent == sdk.surface_std}
        self.bindings = report["bindings"] | {"exports": report["exports"], "reexports": report["reexports"]}
        self.separators = {self.offset(line, col): mode for line, (col, mode) in report["separators"]}
        self.column_scopes = report["columns"], self.bindings["columns"]
        self.catalogs = dict(report["catalogs"])
        self.code_blocks = {i: layout for i, layout in self.catalogs.items() if layout is not None}
        self.selectors = report["columnInputs"]
        self.selector_scopes = {}
        self.column_inputs = [s for s in self.selectors if s["rows"] or s["cells"]]
        self.column_types = {}
        self.input_patterns = set()
        self.static_lists = {}
        self.new_tables = set()
        self.added_inputs = {}
        self.added_defaults = set()
        self.template_lines = {}
        self.templates = report["templates"]
        self.template_uses = {}
        self.private_types = set(self.bindings["privateTypes"])
        self.local_inputs = set(self.bindings["localInputs"])
        self.hidden_catalogs = dict(self.bindings["aliasCatalogs"])
        self.local_exports = set(dict(report["exports"]).get(str(path), ()))
        self.private_codes = {}
        for name in self.local_exports | self.private_types | self.local_inputs:
            site = self.bindings["syntax"].get(name)
            if not isinstance(site, list) or not site[0]:
                continue
            issuer, target = site
            if name in self.private_types and isinstance(target, str) and name != target:
                # A draft type abbreviation also selected its target's codes.
                self.private_codes[name, issuer] = target
            elif issuer == str(path):
                continue
            self.hidden_catalogs.setdefault(name, issuer)
        self.catalog_aliases = {}
        self.dependency_routes = {}
        self.fragment_inputs = set()
        self.shared_templates = {}
        self.shared_calls = {}
        self.instance_inputs = {}
        self.operand_marks = defaultdict(dict)
        self.worker_inputs = {}
        self.worker_windows = {}
        self.receiver_targets = {}
        self.receiver_copies = {}
        self.receiver_variants = {}
        self.selected_methods = set()
        self.method_imports = {}
        self.skipped_workers = defaultdict(dict)
        self.protocol_aliases = {}
        self.supplied_methods = {}
        self.value_calls = []
        self.bound_names = {}
        self.range_reads = defaultdict(set)
        self.member_terms = defaultdict(list)
        self.qualified_reads = defaultdict(set)
        self.type_rows = defaultdict(list)
        self.place_prefixes = defaultdict(set)
        self.type_reads = set()
        self.type_cells = {}
        self.type_operands = {}
        self.type_projections = {}
        self.selected_types = {}
        self.case_receivers = defaultdict(set)
        self.worker_uses = {}
        self.worker_imports = set()
        self.invocations = {tuple(site): calls for site, calls in report["invocations"]}
        self.static_callers = {tuple(site): row for site, row in report["staticCallers"]}
        self.origins = report["origins"]
        self.indents = {}
        self.arguments = {(file, line, col): (single, (Path(dest), row, offset))
                          for (file, (line, col)), (single, (dest, (row, offset))) in report["arguments"]}
        self.signatures = report["signatures"]
        self.worker_choices = {tuple(site): explicit for site, explicit in report["workerChoices"]}
        self.shared_roles = {}
        self.forwarded_heads = {}
        self.renamed_formals = {}
        self.qualified_defaults = {}
        self.selector_marks = {}
        self.member_defaults = {}
        self.member_labels = set()
        self.saved_fields = {}
        self.call_graph = report["callGraph"]
        self.spawn = set(report["spawn"])
        self.procedures = report["procedures"]
        self.frame_slots = report["frameSlots"]
        self.frame_variants = {}
        self.frame_aliases = {}
        self.frame_rows = {}
        self.frame_issuers = {g["frame"]: g["owner"] for p in self.procedures for g in p["grants"]}
        self.sources = report["sources"]
        self.package_workers = {}
        self.package_types = {}
        tokens = []
        for line, col, width in report["tokens"]:
            start = self.offset(line, col)
            end = start + width
            tokens.append(Token(self.text[start:end], start, end, line, col))
        self.set_tokens(tokens)

    def set_tokens(self, tokens):
        """Index the authored tokens by line, offset and spelling."""
        self.tokens = tokens
        self.spellings = set()
        self.token_index = {}
        rows = defaultdict(list)
        for i, token in enumerate(tokens):
            rows[token.line].append(token)
            self.token_index[token.start] = i
            self.spellings.add(token.text)
        self.rows = dict(rows)
        self._declarations = None

    def bundled(self, file, layer="core"):
        """Name an SDK module only when the patch does not include its source."""
        path = Path(file)
        library = self.sdk.core_std if layer == "core" else self.sdk.surface_std
        origin = self.sdk.origin(path)
        if path not in self.files and origin.is_relative_to(library):
            return origin.relative_to(library).as_posix()

    def path_for(self, name):
        # SDK adapters can move a file and rebind its import labels.
        path = self.labels.get(str(name), name)
        key = self.path, path
        if key not in self._paths:
            self._paths[key] = Path(os.path.normpath(self.path.parent / path))
        return self._paths[key]

    def locate(self, name):
        return str(self.path_for(name))

    @cached_property
    def expanded_bindings(self):
        """Index the draft's expanded rows by their authored line and worker site."""
        result = defaultdict(dict)
        path = str(self.path)
        for file, rows in self.origins.items():
            for i, (owner, line, _, _, bindings) in enumerate(rows, 1):
                if (owner or file) == path:
                    result[line][file, i] = bindings
        return result

    def authored(self, filename, line, column, *, argument=False, single=False, dedented=True):
        """Follow the compiler's reverse substitution history for an expanded row."""
        path = self.path_for(filename)
        filename = str(path)
        if dedented:
            column += self.indents.get((filename, line), 0)
        if argument and (loc := self.arguments.get((filename, line, column))):
            name, position = loc
            if single or not name:
                return position
        rows = self.origins.get(filename)
        if rows:
            file, line, changes, _, _ = rows[line - 1]
            if file and file != filename:
                path = Path(file)
            for start, removed, inserted in changes:
                if column > start + inserted:
                    column += removed - inserted
                elif column > start:
                    column = start + 1
        return path, line, column

    def argument_span(self, first, last):
        """Locate an operand whose two ends both mapped to one template formal."""
        if not last or first[:2] != last[:2] or self.authored(*first) != self.authored(*last):
            return
        file, row, start = first
        indent = self.indents.get((file, row), 0)
        sites = [v for c in range(start, last[2]) if (v := self.arguments.get((file, row, c + indent)))]
        if not sites or sites[0][0] or sites[-1][0]:
            return
        path, row, col = sites[0][1]
        end = sites[-1][1]
        if path not in self.files or end[:2] != (path, row):
            return
        arg = self.files[path]
        i = arg.index_at(arg.offset(row, end[2]))
        return arg, (arg.offset(row, col), arg.tokens[i].end)

    def _result_bindings(self):
        # If one specialization needs an annotation, it must fit every
        # worker selected at that binder, including ordinary procedures.
        events = self.trace("alias_binding")
        typed = {}
        for pos, (site, (_, (retain, (slot, _)))) in events:
            if retain:
                typed.setdefault(pos, set()).add(result_slot(self, site, slot))
        self._traces["alias_binding"] = [
            (pos, (site, ty, slot, rows))
            for pos, (site, (ty, (_, (slot, rows)))) in events
            if pos in typed and result_slot(self, site, slot) in typed[pos]
        ]

    def _choice_inputs(self):
        records = self.trace("numbers")
        arms = {(r.first, r.last): area for _, r in records
                if r.reason == "arm" and (area := self.argument_span(r.first, r.last))}
        if not arms:
            return
        retained = self._traces["numbers"] = []
        for pos, read in records:
            area = arms.get((read.first, read.last))
            if area and read.reason in ("arm", "value", "choice", "representation", "digit", "subtract",
                                         "negated", "bound", "naturalBound", "magnitude", "wrappedMagnitude"):
                caller, span = area
                caller._traces.setdefault("choice_inputs", []).append((span, read, self, pos))
            else:
                retained.append((pos, read))

    def enclosing(self, source, pos=None):
        """Find the call that supplied an operand, including header defaults."""
        calls = self.invocations.get(source, ())
        if pos is not None and calls:
            row, _ = self.position(pos)
            for i, ((file, line), _) in enumerate(calls):
                if row in (line, self.template_lines.get(line)) and self.locate(file) == str(self.path):
                    return calls[i + 1:]
        return calls

    def request(self, obj):
        if obj["operation"] == "migration" and self._migration is not None:
            return self._migration
        request = json.dumps({"path": str(self.path), "providerFiles": self.libraries, **obj}, ensure_ascii=False)
        data, _ = _run(self.draft, "surfaceCompiler", "request", cwd=self.path.parent,
                       request=request)
        if obj["operation"] == "migration":
            self._migration = data["result"]
        return data["result"]

    def _library_selector(self, filename, pos, provider, row, column):
        """Open the operand passed to the library. Earlier calls may also use it as a type."""
        origin = self.authored(filename, *pos, argument=True, single=True, dedented=False)
        if calls := self.invocations.get((filename, pos[0])):
            (file, line), _ = calls[0]
            caller = self.files.get(Path(self.locate(file)))
            if caller and origin[:2] != (caller.path, line):
                text = provider.read_text().splitlines()[row - 1]
                actuals = dict(dict(caller.trace("template_actuals")).get(line, ()))
                if (key := NAME.match(text, column - 1)) and (arg := actuals.get(key[0])) and arg[0]:
                    return caller.path, line, arg[0]
        return origin

    def collect(self, events, sources):
        # An expanded worker may still contain an unselected static arm.
        emitted = {op["location"] for src in sources.values() for p in src.procedures for op in p["body"]}
        for src in sources.values():
            src.emitted = emitted
        # Static layout drops indentation after template expansion. Undo it first.
        prefixes = defaultdict(set)
        for name, path, data in events:
            if name == "indent":
                self.indents.update(((path, line), width) for line, width in data)
            elif name == "row_names":
                (line, column), (selected, (part, _)) = data
                prefixes[(Path(path), line, column), selected].add(part)
        for name, site, payload in relocate(self, worker_calls(events)):
            if name == "indent":
                continue
            # A flat table uses the catalog's scope. Its .rows selector
            # keeps its spelling even when a template supplies the name.
            table = name == "table_read"
            length = name == "catalog_length"
            if table or length:
                name = "catalog_read"
            if isinstance(site, str):
                src = sources.get(Path(site))
                if src is None and name == "fragment_use":
                    _, (path, declaration) = payload
                    if provider := sources.get(self.path_for(path)):
                        provider._traces.setdefault("external_expansion", []).append(declaration)
            else:
                argument = isinstance(site, dict)
                filename, head = site["argument"] if argument else site
                line, column = head
                if name == "worker_reads":
                    payload = (filename, line), payload[1]
                body = self.authored(filename, line, column) if name in ("worker_alias", "value_ops") else None
                # One visible code family binds before static layout. Multiple
                # families choose their member after the loop body is dedented.
                dedented = name not in ("range_columns", "row_collection")
                if name == "member_prefixes":
                    payload, dedented = payload
                member = name in ("member_shadows", "bare_members", "member_prefixes")
                # A comma belongs to the set that consumed a substituted name.
                gap = name == "member_prefixes" and payload == ","
                type_rows = None
                spelling = name in ("syntax_read", "catalog_read", "cast_read", "type_part", "place_write",
                                    "member_shadows", "column_label")
                if name in ("row_code", "column_label"):
                    head, payload = payload
                if spelling and isinstance(payload, list):
                    payload, type_rows = payload
                if member or spelling or name in ("alias_read", "shared_roles", "row_code", "column_schemas", "signature_read",
                                      "row_collection", "all_fields", "cell_integer",
                                      "builtins", "value_ops", "worker_alias", "type_arguments", "scalar_place", "alias_binding",
                                      "implicit_input", "case_owner", "worker_access", "receiver_defaults", "resident_order",
                                      "worker_place", "type_place"):
                    payload = (filename, line), payload
                if name == "resident_order":
                    _, (_, order) = payload
                    for role in order[3]:
                        if role[1] is not None:
                            role[1] = self.authored(filename, *role[1])
                if name == "resident_index":
                    expansion, (slot, (kind, pos)) = payload
                    payload = (filename, line), expansion, slot, kind, self.authored(filename, *pos)
                if name == "receiver_defaults":
                    site, (rows, (colon, values)) = payload
                    payload = site, rows, self.authored(filename, *colon) if colon else None, values
                if name == "byte_index":
                    payload = (filename, line, column), payload
                if name == "numbers":
                    ty, (reason, (end, rows)) = payload
                    last = (self.locate(end[0]), *end[1]) if end else None
                    payload = Operand(ty, reason, (filename, line, column), last, rows)
                elif name == "worker":
                    target, (worker, formals) = payload
                    payload = Worker((self.locate(filename), line), target, worker, formals)
                quoted_slot = name == "slot_join" and payload.startswith("`")
                single = member or quoted_slot or name in (
                    "names", "alias_read", "columns", "byte_writers", "value_ops", "worker_alias", "cell_integer",
                    "storage_places", "storage_labels", "instruction_calls")
                if not table and name in ("syntax_read", "catalog_read", "member_shadows", "columns"):
                    # A substitution may supply the whole read or just its root.
                    # Retain the expansion and both possible sites of its selector.
                    home = actual = self.authored(filename, line, column)
                    # A written column indexes in the body. An argument supplying
                    # just its catalog does not also name the flat table.
                    if not (name == "columns" and (author := sources.get(home[0]))
                            and columns.dotted_read(author.text, author.offset(*home[1:]))):
                        actual = self.authored(filename, line, column, argument=True, single=True)
                    event = payload
                    if name == "columns":
                        event = (filename, line), payload, actual if actual != home else None
                    for caller, at, col in {home, actual}:
                        if file := sources.get(caller):
                            pos = file.offset(at, col)
                            file._traces.setdefault("selected_" + name, []).append((pos, event))
                            if name == "member_shadows":
                                # Static selection names the body token. Its
                                # first part may belong to a forwarded input.
                                if parts := prefixes.get((home, event[1])):
                                    file.place_prefixes[pos, *event].update(parts)
                                if type_rows:
                                    file.type_rows[pos, *event].append(type_rows)
                label_at, dotted = None, False
                if name in ("row_code", "column_label", "catalog_read"):
                    use = self.locate(filename), line
                    label_at = column - 1 + self.indents.get(use, 0)
                    if name != "row_code" and not table and (actual := self.arguments.get((*use, label_at + 1))):
                        single_name, (file, row, col) = actual
                        if not single_name and (caller := sources.get(file)):
                            start = caller.offset(row, col)
                            if name == "column_label":
                                caller.member_terms[start].append((payload[0], type_rows or (), payload[1]))
                            else:
                                dotted = columns.dotted_read(caller.text, start)
                path, line, column = self.authored(filename, line, column, dedented=dedented,
                                                   argument=argument or single, single=single and not gap)
                if name == "row_collection" and path not in sources:
                    path, line, column = self._library_selector(filename, site[1], path, line, column)
                if name == "range_columns":
                    origin, (header, terms) = payload
                    payload = (self.path_for(origin), *header), terms
                src = sources.get(path)
                if src is None and name == "assignments":
                    # A supplied fragment may introduce a local even when
                    # the SDK owns the procedure header.
                    caller, at = payload["site"]
                    write, row, col = self.authored(caller, *at)
                    if src := sources.get(write):
                        payload = dict(payload, external_frame=(self.locate(filename), f"{path}:{line}"))
                        line, column = row, col
                if src:
                    payload = src.offset(line, column), payload
                    if length:
                        pos, (at, label) = payload
                        src.member_terms[pos].append((at, type_rows or (), label + "::*.len"))
                    if name in ("row_code", "column_label") or (
                            name == "catalog_read" and (table or dotted or columns.dotted_read(src.text, payload[0]))):
                        pos, (at, label) = payload
                        rows = type_rows or ()
                        role = "table" if table else "catalog"
                        if name == "row_code":
                            rows, (role, label) = label
                        elif name == "column_label":
                            # A supplied selector owns the whole indexed name.
                            # An input with its own index supplies a value
                            # whose catalog and column can vary independently.
                            origin, row, col = self.authored(filename, *head)
                            if origin == path and row == line:
                                term = NAME.match(src.text, src.offset(row, col))
                                if (term and term.start() <= pos < term.end()
                                        and columns.OPEN_INDEX.match(src.text, term.end())):
                                    env = src.expanded_bindings[line].get(use, {})
                                    if "[" not in env.get(term[0], env.get(term[0].strip("{}"), "")):
                                        src.member_terms[term.start()].append((at, rows, label))
                                        continue
                            src.member_terms[pos].append((at, rows, label))
                            _, sep, label = label.rpartition("::")
                            if not sep:
                                continue
                            role = "column"
                        src.qualified_reads[filename, *head].add(pos)
                        src._traces.setdefault("row_code", []).append((pos, (at, (rows, (role, label, label_at)))))
                        if name != "catalog_read":
                            continue
                    if type_rows is not None and not member:
                        pos, (at, value) = payload
                        root = value.partition("<")[0].partition(".")[0]
                        src.type_rows[pos, at, root].append(type_rows)
                    if name == "methods":
                        pos, (method, target, origin, _, _, protocol) = payload
                        pair = method.partition("<")[0], target.partition("<")[0]
                        src.receiver_targets.setdefault(pos, {})[pair] = origin, protocol
                    if name == "range_columns":
                        pos, (group, (keys, term)) = payload
                        if term != "..":
                            at = pos, self.locate(filename), head[0]
                            src.range_reads[at].update((group, k) for k in keys)
                    if name == "worker_access":
                        pos, (at, (access, plan)) = payload
                        if src.worker_windows.setdefault(pos, plan) != plan:
                            src.review(pos, "expanded calls need different indexed window selections")
                        payload = pos, (at, access)
                    if name == "worker_place":
                        pos, (at, (root, (_, rows))) = payload
                        src.type_rows[pos, at, root].append(rows)
                    if body:
                        pos, (expanded, (worker, value)) = payload
                        rows = site.get("rows", ())
                        indices = tuple((tuple(at), i) for at, (i, _) in rows)
                        key = pos, expanded, worker, body, indices
                        _, aliases, quotes = src.worker_uses.setdefault(key, (rows, set(), set()))
                        if name == "worker_alias":
                            aliases.add(tuple(value))
                        else:
                            quotes.add(not value)
                elif name == "frame_local":
                    caller, local = payload
                    if client := sources.get(self.path_for(caller)):
                        at = site["argument"] if argument else site
                        client._traces.setdefault("sdk_local", []).append((at, local))
                elif name == "value_ops":
                    _, (spelling, builtin) = payload
                    if not builtin:
                        self._traces.setdefault("external_workers", []).append((f"{path}:{line}", spelling))
            if src:
                if name in ("fragment_use", "family_use"):
                    (line, (caller, (member, issuer))), declaration = payload
                    if scope := sources.get(src.path_for(caller)):
                        key = member, src.locate(issuer)
                        scope.template_uses.setdefault(key, set()).add(f"{src.path}:{line}")
                    payload = line, declaration
                if name == "frame_operands":
                    line, (caller, uses) = payload
                    if scope := sources.get(src.path_for(caller)):
                        scope.frame_issuers.update((f, src.locate(owner)) for _, (f, owner) in uses)
                    payload = line, [word for word, _ in uses if "." in word]
                if table:
                    src._traces.setdefault("table_read", []).append(payload)
                # The shared syntax trace also contains catalog reads. Keep the
                # original type sites so T[n] can retain either interpretation.
                if name in ("syntax_read", "cast_read"):
                    src.type_reads.add(payload)
                if name in ("catalog_read", "cast_read"):
                    src._traces.setdefault("syntax_read", []).append(payload)
                src._traces.setdefault(name, []).append(payload)
        for src in sources.values():
            src._result_bindings()
            src._choice_inputs()


def worker_calls(events):
    """Keep each selected worker, its operands and its static row together."""
    for event in events:
        kind, site, data = event
        if kind == "value_ops" and data[1]:
            yield "builtins", site["argument"], (site["rows"], (data[0], None))
        if kind in ("forwarding", "fragment_roles"):
            file, (line, _) = site["argument"] if isinstance(site, dict) else site
            roles = data
            if kind == "forwarding":
                mode, fields = data
                roles = {name.partition(".")[0] for name, arg in fields
                         if (mode in ("scope", "frame") and arg != "")
                         or (mode == "mixed" and arg and arg.split()[-1].lstrip("&") == name)}
            yield "expanded_roles", site, ((file, line), roles)
        if kind != "worker_call":
            yield event
            continue
        name, (rows, (local, (mode, (order, windows)))) = data
        file, (line, column) = site
        yield "worker_target", file, (line, (column, (name, rows)))
        yield "worker_access", site, ((name, rows, local, mode, order), windows)
        if order:
            yield "call_order", site, order


def locate_site(site, locate):
    if isinstance(site, str):
        return locate(site)
    pos = site["argument"] if isinstance(site, dict) else site
    pos[0] = locate(pos[0])
    return site


def load_file(path, draft, libraries=()):
    report, events = _run(draft, "observe491", path, *libraries)
    sdk = SDK(draft)
    sdk.record(report.pop("redirects"))
    views = report.pop("files")
    files = {Path(p): Draft(Path(p), sdk, report | view) for p, view in views.items()}
    src = files[path]
    src.files = files
    for kind, site, row in events:
        if kind == "methods":
            method, target, origin, mode, receiver, protocol = row
            symbols = report["moduleSymbols"].get(origin)
            if symbols and site[0] == origin and not protocol:
                # An aliased import and a standalone visit observe the same
                # provider method through different checked worker names.
                def local(name):
                    stem, mark, args = name.partition("<")
                    return symbols.get(stem, stem) + mark + args

                row[:] = [method, local(target), origin, mode, local(receiver), protocol]
    return src, [(name, locate_site(site, src.locate), data) for name, site, data in events]


def observe(path: Path, draft: Path) -> Draft:
    path, draft = path.resolve(), draft.resolve()
    src, events = load_file(path, draft)
    src.collect(events, src.files)
    return src


def collect(sources, events):
    """A template's authored arguments and body can belong to different files."""
    origins, arguments, invocations, static_callers = {}, {}, {}, {}
    for src in sources.values():
        origins.update(src.origins)
        invocations.update(src.invocations)
        static_callers.update(src.static_callers)
        arguments.update(src.arguments)
    indents = {}
    for src in sources.values():
        src.origins = origins
        src.invocations = invocations
        src.static_callers = static_callers
        src.arguments = arguments
        src.files = sources
        src.indents = indents
    if sources:
        next(iter(sources.values())).collect(events, sources)
    sites, renames = columns.disambiguate(sources)
    selectors = columns.selector_sites(sources, arguments, renames)
    for src in selectors:
        src.row_codes = substitutions.row_codes(src, selectors)
    for src in sources.values():
        # An expansion can consume the caller's only use of an imported
        # fragment. Recover it before the package selects dependencies.
        declared = dict(src.bindings["origins"])
        for path, name, origin, row in src.trace("fragment_read"):
            caller = sources.get(src.path_for(path))
            if caller and caller is not src and origin not in (str(src.path), declared.get(name)):
                caller.bindings["used"].append(name)
                src.fragment_inputs.add((row[1], name))
        columns.rewrite(src, sites, selectors[src])
    scoped_codes.rewrite(sources)


def observe_files(paths, draft: Path, libraries=()):
    draft = draft.resolve()
    sources, events = {}, []
    providers = [str(p.resolve()) for p in libraries]
    pending = [(path, path, providers, {path}) for path in map(Path.resolve, paths)]
    while pending:
        root, path, selected, captured = pending.pop()
        if path in sources:
            if sources[path].libraries != selected:
                sources[path].review(0, "the callers selected different providers")
            continue
        try:
            src, traces = load_file(path, draft, selected)
        except Rejected:
            if path == root:
                raise
            # A draft file can instantiate a family with types visible only
            # from its importer. Retain those dependencies as named imports.
            src, traces = load_file(path, draft, [*selected, str(root)])
        sources[path] = src
        # The draft captures a brace graph as one unit. Its lexical members
        # share that unit's providers without separate physical visits.
        inherited = dict.fromkeys(src.labels.values(), selected) | src.inherited
        # The root has already resolved its closure. Revisiting an ancestor
        # from a provider must not replace that original selection.
        for p in map(Path, src.sources):
            if p not in captured and not src.sdk.includes(p):
                captured.add(p)
                if p in src.files and p not in sources:
                    sources[p] = src.files[p]
                else:
                    pending.append((root, p, inherited.get(str(p), []), captured))
        events.extend(traces)
    collect(sources, events)
    return sources
