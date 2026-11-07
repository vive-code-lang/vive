"""Compiler-owned, default-off correspondence for the internal scope pilot.

Lineage is syntax metadata, never typed/prepared authority. The completed ledger
contains only final object references and immutable source inventories. It grants
no admission, provider freshness, public facts basis or edit authority.
"""
from dataclasses import dataclass, fields, replace

from .authored_sites import (AuthoredIndex, AuthoredIndexError, BindingSite,
                             FunctionSite, StatementSite, _ObjectRef, _fail, _span)


@dataclass(frozen=True)
class Unavailable:
    reason: str


@dataclass(frozen=True)
class Lineage:
    function: int
    raw: int | None
    entry: int | None = None
    declarations: tuple = ()
    expected: tuple | None = None
    role: str | None = None
    anchor: int | None = None

    def copy_to(self, target):
        target._scope_origin = self
        return target

    def synthetic(self, role, *, declarations=()):
        return Lineage(self.function, None, declarations=declarations,
                       role=role, anchor=self.raw if self.raw is not None else self.anchor)


# Every synthesized Node is explicitly allocated by one of these transformations.
# The final partition also validates the role's concrete node kind and function.
ROLES = {
    'acquire-ok': ('arm',), 'acquire-err': ('arm',),
    'acquire-refusal': ('call', 'result', 'return', 'name'),
    'pattern-selected': ('arm',), 'pattern-discard': ('arm',),
    'cleanup': ('call', 'name', 'arm', 'match', 'owner_match', 'assign', 'result', 'return'),
    'propagation': ('arm', 'match', 'owner_match', 'name', 'assign'),
    'primary-error': ('bind',),
}


@dataclass(frozen=True)
class Declaration:
    function: int
    ordinal: int
    span: tuple
    name: str
    mode: str | None


@dataclass(frozen=True)
class Entry:
    function: int
    ordinal: int
    span: tuple
    kind: str
    visible: int | None


@dataclass(frozen=True)
class Function:
    ordinal: int
    span: tuple
    name: str
    parameters: tuple


@dataclass(frozen=True)
class Ledger:
    source: str
    source_name: str
    functions: tuple
    declarations: tuple
    entries: tuple
    nodes: tuple
    bindings: tuple
    resolutions: tuple
    entry_resolutions: tuple
    function_resolutions: tuple
    raw_inventory: tuple
    scopes: tuple


def _node_lineage(node):
    return getattr(node, '_scope_origin', None)


class Builder:
    """Created only at the actual check_parsed parse, before private preparation."""
    def __init__(self, source, parsed, functions):
        self.source = source
        identity = getattr(parsed, '_scope_parse_identity', None)
        self.source_name = (identity[1] if type(identity) is tuple and len(identity) == 3
                            and identity[0] == source and identity[2] is functions else None)
        self.functions, self.declarations, self.entries = [], [], []
        self.raw = 0
        self.raw_inventory = []
        self.scopes = []
        self.available = self._eligible(parsed, functions)
        if self.available:
            self._capture(functions)

    def _eligible(self, parsed, functions):
        from .failure_scopes import walk
        if (not isinstance(self.source_name, str) or not self.source_name
                or getattr(parsed, 'imports', ()) or len(parsed.resources) != 1
                or parsed.public.intersection(parsed.resources)
                or any(value is None for value in parsed.resources.values())
                or getattr(parsed, 'core_projection_groups', ())):
            return False
        marked = False
        for fn in functions.values():
            if fn.core_target is not None or any(getattr(fn, name, None) is not None
                    for name in ('forwarding', 'lexical', 'projection_origin')):
                return False
            nodes = tuple(walk(fn.body))
            markers = [n for n in nodes if n.kind == 'failure_scope']
            patterns = [n for n in nodes if n.kind == 'pattern_bind']
            if any(n.kind in ('for', 'while') for n in nodes):
                return False
            if markers:
                marked = True
                if (len(markers) != 1 or len(patterns) != 1
                        or not any(n is markers[0] for n in fn.body)
                        or not any(n is patterns[0] for n in fn.body)):
                    return False
            elif patterns:
                return False
        return marked

    def _capture(self, functions):
        for fi, fn in enumerate(functions.values()):
            parameters, env, visible = [], {}, None
            declaration_count, entry_count = 0, 0
            def declare(token, mode=None):
                key = len(self.declarations)
                nonlocal declaration_count
                ordinal = declaration_count
                declaration_count += 1
                self.declarations.append(Declaration(fi, ordinal, _span(token), token.text, mode))
                return key
            def extend(parent, name, declaration):
                key = len(self.scopes)
                self.scopes.append((parent, name, declaration))
                return key
            for token, _ in fn.params:
                key = declare(token, fn.modes.get(token.text))
                parameters.append(key)
                env[token.text] = key
                visible = extend(visible, token.text, key)
            fn._scope_function = fi
            fn._scope_parameters = tuple(parameters)
            self.functions.append(Function(fi, _span(fn.token), fn.name, tuple(parameters)))

            def mark(node, *, entry=None, declarations=(), expected=None):
                lineage = Lineage(fi, self.raw, entry, tuple(declarations), expected)
                self.raw += 1
                self.raw_inventory.append((node.kind, lineage))
                lineage.copy_to(node)
                return lineage

            def expression(node, environment):
                expected = ((environment.get(node.value),) if node.kind == 'name' else None)
                mark(node, expected=expected)
                for child in node.children:
                    expression(child, environment)

            def block(nodes, environment, visibility):
                environment = dict(environment)
                nonlocal entry_count
                for node in nodes:
                    ordinal = entry_count
                    entry_count += 1
                    key = len(self.entries)
                    self.entries.append(Entry(fi, ordinal, _span(node.token), node.kind,
                                              visibility))
                    lineage = mark(node, entry=key)
                    if node.kind in ('bind', 'assign', 'return', 'failure_scope'):
                        expression(node.children[0], environment)
                        if node.kind == 'bind':
                            declaration = declare(node.token)
                            replace(lineage, declarations=(declaration,)).copy_to(node)
                            environment[node.token.text] = declaration
                            visibility = extend(visibility, node.token.text, declaration)
                        elif node.kind == 'assign':
                            replace(lineage, expected=(environment.get(node.token.text),)).copy_to(node)
                        elif node.kind == 'failure_scope':
                            token = node.value[1]
                            declaration = declare(token)
                            replace(lineage, declarations=(declaration,)).copy_to(node)
                            environment[token.text] = declaration
                            visibility = extend(visibility, token.text, declaration)
                    elif node.kind == 'pattern_bind':
                        expression(node.children[0], environment)
                        # Mismatch sees the old scope, before the selected payload.
                        declarations = tuple(None if t.text == '_' else declare(t) for t in node.value)
                        replace(lineage, declarations=declarations).copy_to(node)
                        block(node.children[1], environment, visibility)
                        for t, d in zip(node.value, declarations):
                            if d is not None:
                                visibility = extend(visibility, t.text, d)
                        environment.update((t.text, d) for t, d in zip(node.value, declarations) if d is not None)
                    elif node.kind == 'if':
                        expression(node.children[0], environment)
                        for branch in node.children[1:]:
                            block(branch, environment, visibility)
                    elif node.kind == 'match':
                        expression(node.children[0], environment)
                        for arm in node.value:
                            inner, inner_visible = dict(environment), visibility
                            declarations = tuple(None if t.text == '_' else declare(t) for t in arm.value)
                            mark(arm, declarations=declarations)
                            inner.update((t.text, d) for t, d in zip(arm.value, declarations) if d is not None)
                            for t, d in zip(arm.value, declarations):
                                if d is not None:
                                    inner_visible = extend(inner_visible, t.text, d)
                            block(arm.children, inner, inner_visible)
                    else:
                        self.available = False
            block(fn.body or (), env, visible)
            from .failure_scopes import walk
            for node in walk(fn.body):
                lineage = _node_lineage(node)
                self.raw_inventory[lineage.raw] = (node.kind, lineage)

    def finish(self, checked):
        if not self.available:
            return Unavailable('profile')
        from .core_calls import TransitionCall, VariantCall
        if (any(getattr(checked, field, ()) for field in
                ('host_schemas', 'pending_resources', 'operation_functions', 'core_instances'))
                or checked.interface_profile(checked.functions.values()) != 'scalar-0'
                or any(checked.owns(kind) for kind in checked.sums.values())
                or any(isinstance(plan, (TransitionCall, VariantCall)) for plan in
                       (*checked.externals.values(), *checked.variant_providers.values()))):
            return Unavailable('profile')
        try:
            return self._resolve(checked)
        except AuthoredIndexError as error:
            return Unavailable(error.reason)

    def _validate_lexical(self, functions, resolutions):
        """Check every final name, including generated routing, by lexical identity.

        Scope links share their parents; deep generated continuations neither
        recurse on the host stack nor copy all preceding scalar locals per arm.
        This verifies final bindings, without deriving any authored association.
        """
        def lookup(environment, name):
            while environment is not None:
                local, environment = environment
                if name in local:
                    return local[name]
            return None

        for fi, function in functions:
            parameters = self.functions[fi].parameters
            environment = ({token.text: resolutions[key] for (token, _), key in
                            zip(function.params, parameters)}, None)
            pending = [('block', iter(function.body or ()), environment)]
            while pending:
                operation, value, environment = pending.pop()
                if operation == 'declare':
                    environment[0][value.token.text] = value.binding
                elif operation == 'expression':
                    if value.kind == 'name' and value.binding is not lookup(environment, value.value):
                        _fail('correspondence', 'final name lost its exact lexical Binding')
                    pending.extend(('expression', child, environment) for child in reversed(value.children))
                else:
                    node = next(value, None)
                    if node is None:
                        continue
                    pending.append(('block', value, environment))
                    if node.kind in ('bind', 'assign', 'return'):
                        if node.kind == 'bind':
                            pending.append(('declare', node, environment))
                        elif node.kind == 'assign' and node.binding is not lookup(environment, node.token.text):
                            _fail('correspondence', 'final assignment lost its exact lexical Binding')
                        pending.append(('expression', node.children[0], environment))
                    elif node.kind == 'if':
                        for branch in reversed(node.children[1:]):
                            pending.append(('block', iter(branch), ({}, environment)))
                        pending.append(('expression', node.children[0], environment))
                    elif node.kind in ('match', 'owner_match', 'transition_match'):
                        for arm in reversed(node.value):
                            local = {token.text: binding for token, binding in zip(arm.value, arm.binding)
                                     if binding is not None}
                            pending.append(('block', iter(arm.children), (local, environment)))
                        pending.append(('expression', node.children[0], environment))
                    else:
                        _fail('correspondence', 'unrecognized final lexical statement')

    def _resolve(self, checked):
        from .failure_scopes import walk
        functions, nodes, bindings = [], [], []
        resolutions, entries = {}, {}
        seen_nodes, seen_bindings, seen_raw = set(), set(), set()

        def declaration(key, binding, fi):
            if (type(key) is not int or not 0 <= key < len(self.declarations)
                    or self.declarations[key].function != fi or binding is None
                    or key in resolutions or id(binding) in seen_bindings
                    or not any(binding is b for b in function.bindings)):
                _fail('correspondence', 'declaration did not resolve once to its final function Binding')
            row = self.declarations[key]
            if (binding.token.line != row.span[0] or binding.token.column != row.span[1]
                    or binding.token.source != self.source_name or binding.name != binding.token.text):
                _fail('correspondence', 'final declaration changed its captured token anchor')
            resolutions[key] = binding
            seen_bindings.add(id(binding))
            bindings.append((fi, binding, key, None, None))

        for function in checked.functions.values():
            fi = getattr(function, '_scope_function', None)
            if (type(fi) is not int or not 0 <= fi < len(self.functions)
                    or any(row[0] == fi for row in functions)):
                _fail('correspondence', 'function transfer was lost or duplicated')
            row = self.functions[fi]
            if (function.name != row.name or _span(function.token) != row.span
                    or function.token.source != self.source_name):
                _fail('correspondence', 'function changed its captured declaration anchor')
            functions.append((fi, function))
            parameters = getattr(function, '_scope_parameters', None)
            if parameters != self.functions[fi].parameters or len(parameters) != len(function.params):
                _fail('correspondence', 'parameter transfer changed')
            for binding in function.bindings:
                parameter = getattr(binding, '_scope_parameter', None)
                if parameter is not None:
                    declaration(parameter, binding, fi)
            for node in walk(function.body):
                lineage = _node_lineage(node)
                if (not isinstance(lineage, Lineage) or type(lineage.function) is not int
                        or lineage.function != fi or id(node) in seen_nodes
                        or type(lineage.declarations) is not tuple
                        or any(key is not None and type(key) is not int for key in lineage.declarations)
                        or lineage.expected is not None and (type(lineage.expected) is not tuple
                            or any(type(key) is not int for key in lineage.expected))):
                    _fail('correspondence', 'final syntax lacks a unique compiler lineage')
                seen_nodes.add(id(node))
                anchor = lineage.raw if lineage.raw is not None else lineage.anchor
                if type(anchor) is not int or not 0 <= anchor < len(self.raw_inventory):
                    _fail('correspondence', 'syntax lineage has no captured parent')
                raw_kind, raw_lineage = self.raw_inventory[anchor]
                if raw_lineage.function != fi:
                    _fail('correspondence', 'syntax lineage crossed a function boundary')
                if lineage.role is not None:
                    if lineage.role not in ROLES or node.kind not in ROLES[lineage.role]:
                        _fail('correspondence', 'unrecognized synthetic role')
                    if lineage.role.startswith('acquire-') and raw_kind != 'failure_scope':
                        _fail('correspondence', 'acquisition role lost its marker parent')
                    if lineage.role.startswith('pattern-') and raw_kind != 'pattern_bind':
                        _fail('correspondence', 'pattern role lost its pattern parent')
                    declarations = (raw_lineage.declarations if lineage.role in ('acquire-ok', 'pattern-selected')
                                    or lineage.role == 'propagation' and node.kind == 'arm'
                                    and node.token.text == 'Ok' and raw_kind == 'bind' else ())
                    expected = raw_lineage.synthetic(lineage.role, declarations=declarations)
                    if lineage.role == 'primary-error':
                        if raw_kind != 'return':
                            _fail('correspondence', 'primary error carry lost its return parent')
                        expected = replace(expected, entry=raw_lineage.entry)
                    if lineage != expected:
                        _fail('correspondence', 'synthetic association differs from its captured parent')
                else:
                    expected = (replace(raw_lineage, declarations=()) if raw_kind in
                                ('failure_scope', 'pattern_bind') or raw_kind == 'bind' and node.kind == 'match' else raw_lineage)
                    allowed_kind = {'failure_scope': ('match', 'owner_match'),
                                    'pattern_bind': ('match',), 'match': ('match', 'owner_match', 'transition_match'),
                                    'bind': ('bind', 'match'), 'call': ('call', 'convert', 'result')}.get(raw_kind, (raw_kind,))
                    if lineage != expected or node.kind not in allowed_kind or anchor in seen_raw:
                        _fail('correspondence', 'authored syntax transfer changed or duplicated its identity')
                    seen_raw.add(anchor)
                nodes.append((fi, node, lineage))
                if lineage.entry is not None:
                    key = lineage.entry
                    if (type(key) is not int or not 0 <= key < len(self.entries)
                            or self.entries[key].function != fi or key in entries):
                        _fail('correspondence', 'authored entry transfer was lost or duplicated')
                    row = self.entries[key]
                    if (node.token.line != row.span[0] or node.token.column != row.span[1]
                            or node.token.source != self.source_name):
                        _fail('correspondence', 'entry changed its captured before-evaluation anchor')
                    entries[key] = node
                declared = (node.binding,) if node.kind == 'bind' else node.binding if node.kind == 'arm' else ()
                if lineage.declarations:
                    if len(lineage.declarations) != len(declared):
                        _fail('correspondence', 'declaration transfer has the wrong payload arity')
                    for key, binding in zip(lineage.declarations, declared):
                        if key is not None:
                            declaration(key, binding, fi)
                        elif binding is not None:
                            _fail('correspondence', 'discarded authored payload bound a value')
                for binding in declared:
                    if binding is not None and id(binding) not in seen_bindings:
                        if lineage.role is None:
                            _fail('correspondence', 'unaccounted final Binding')
                        seen_bindings.add(id(binding))
                        bindings.append((fi, binding, None, lineage.role, node))
            if {id(b) for b in function.bindings} != {id(b) for f, b, *_ in bindings if f == fi}:
                _fail('correspondence', 'final Binding partition is incomplete')
        if (len(functions) != len(self.functions) or len(resolutions) != len(self.declarations)
                or len(entries) != len(self.entries)):
            _fail('correspondence', 'authored inventory has a lost correspondence')
        for _, node, lineage in nodes:
            if lineage.expected is not None:
                if len(lineage.expected) != 1 or node.binding is not resolutions.get(lineage.expected[0]):
                    _fail('correspondence', 'authored name does not resolve to its exact final Binding')
        self._validate_lexical(functions, resolutions)
        return Ledger(self.source, self.source_name, tuple(self.functions), tuple(self.declarations),
                      tuple(self.entries), tuple(nodes), tuple(bindings),
                      tuple(sorted(resolutions.items())), tuple(sorted(entries.items())),
                      tuple(sorted(functions)), tuple(self.raw_inventory), tuple(self.scopes))


def _metadata_snapshot(value):
    """Copy primitive metadata; keep final objects as shallow alias references."""
    from .model import Binding, Function as CheckedFunction, Node
    output, active, pending = [], set(), [('visit', value)]
    while pending:
        operation, item = pending.pop()
        if operation == 'leave':
            active.remove(item)
            output.append(('leave',))
        elif operation == 'field':
            output.append(('field', item))
        elif item is None or type(item) in (str, int, bool):
            output.append(('scalar', type(item), item))
        elif isinstance(item, (Binding, CheckedFunction, Node)):
            output.append(('object', type(item), _ObjectRef(item)))
        else:
            identity = id(item)
            if identity in active:
                _fail('correspondence', 'cyclic origin metadata')
            active.add(identity)
            pending.append(('leave', identity))
            if isinstance(item, (tuple, list)):
                output.append(('container', type(item), len(item)))
                pending.extend(('visit', child) for child in reversed(item))
            elif type(item) in (Ledger, Lineage, Function, Declaration, Entry,
                                FunctionSite, BindingSite, StatementSite):
                output.append(('row', type(item)))
                for field in reversed(fields(item)):
                    pending.extend((('visit', getattr(item, field.name)), ('field', field.name)))
            else:
                _fail('correspondence', 'unrecognized origin metadata')
    return tuple(output)


def _ledger_snapshot(ledger):
    return _metadata_snapshot(ledger)


class ScopeIndex(AuthoredIndex):
    def __init__(self, ledger, checked):
        self._ledger = ledger
        functions = dict(ledger.function_resolutions)
        declarations = dict(ledger.resolutions)
        entries = dict(ledger.entry_resolutions)
        function_sites = [FunctionSite(functions[row.ordinal], row.ordinal, row.span) for row in ledger.functions]
        binding_sites = [BindingSite(functions[row.function], declarations[key], row.ordinal,
                                     row.span, row.mode, row.name)
                         for key, row in enumerate(ledger.declarations)]
        statement_sites = [StatementSite(functions[row.function], entries[key], row.ordinal,
                                         row.span, row.kind, ())
                           for key, row in enumerate(ledger.entries)]
        super().__init__(ledger.source_name, function_sites, binding_sites, statement_sites, checked)
        self._origin_snapshot = _ledger_snapshot(ledger)
        self._index_snapshot = self._metadata_snapshot()

    def visible_bindings(self, function, node):
        self._statement_site(function, node)
        entries = [key for key, final in self._ledger.entry_resolutions if final is node]
        if len(entries) != 1:
            _fail('correspondence', 'entry lacks a unique authored lexical environment')
        visibility = self._ledger.entries[entries[0]].visible
        declarations, result = dict(self._ledger.resolutions), {}
        while visibility is not None:
            parent, name, declaration = self._ledger.scopes[visibility]
            if name not in result:
                result[name] = declarations[declaration]
            visibility = parent
        return result

    def _metadata_snapshot(self):
        return _metadata_snapshot((self.source_name, self.functions, self.bindings, self.statements))

    def require_current(self, checked):
        super().require_current(checked)
        try:
            unchanged = (getattr(checked, '_scope_origin_ledger', None) is self._ledger
                         and _ledger_snapshot(self._ledger) == self._origin_snapshot
                         and self._metadata_snapshot() == self._index_snapshot)
        except AuthoredIndexError:
            unchanged = False
        if not unchanged:
            _fail('stale-model', 'origin ledger or index changed after indexing')


def index_scope_origins(source, checked, *, source_name):
    """Consume only completed compiler tracing; never reconstruct lost authority."""
    if getattr(checked, '_ownership_validated', None) is not True:
        _fail('not-normal-checked', 'complete ordinary custody is required')
    if not isinstance(source, str) or checked.source != source:
        _fail('source-mismatch', 'authored and checked source bytes must match')
    ledger = getattr(checked, '_scope_origin_ledger', None)
    if ledger is None:
        _fail('ambiguous-origin', 'the checking parse did not trace authored origins')
    if isinstance(ledger, Unavailable):
        _fail(ledger.reason, 'origin tracing is unavailable for this completed source')
    if not isinstance(ledger, Ledger):
        _fail('correspondence', 'invalid compiler origin ledger')
    if ledger.source != source or ledger.source_name != source_name:
        _fail('source-mismatch', 'source content and exact parse label must match')
    # Revalidate all alias correspondences against the final model and inventories.
    builder = object.__new__(Builder)
    builder.source, builder.source_name = ledger.source, ledger.source_name
    builder.functions, builder.declarations, builder.entries = ledger.functions, ledger.declarations, ledger.entries
    builder.raw_inventory = ledger.raw_inventory
    builder.raw = len(ledger.raw_inventory)
    builder.scopes = ledger.scopes
    # A second parse validates only primitive source inventories. It supplies no
    # association with checked objects: those must survive explicit transfers.
    from .failure_scopes import _Parser, _Parsed
    parser = _Parser(source, source_name=source_name)
    module, domains, functions = parser.parse()
    verification = Builder(source, _Parsed(parser, module, domains, functions), functions)
    verified_inventory = (tuple(verification.functions), tuple(verification.declarations),
                          tuple(verification.entries), tuple(verification.raw_inventory), tuple(verification.scopes))
    ledger_inventory = (ledger.functions, ledger.declarations, ledger.entries, ledger.raw_inventory, ledger.scopes)
    if not verification.available or _metadata_snapshot(verified_inventory) != _metadata_snapshot(ledger_inventory):
        _fail('correspondence', 'origin inventory differs from the exact authored source')
    fresh = builder._resolve(checked)
    if _ledger_snapshot(fresh) != _ledger_snapshot(ledger):
        _fail('correspondence', 'final objects differ from the completed compiler correspondence')
    return ScopeIndex(ledger, checked)
