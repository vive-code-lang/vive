"""Compiler-owned, default-off correspondence for the internal scope pilot.

Lineage is syntax metadata, never typed/prepared authority. The completed ledger
contains only final object references and immutable source inventories. It grants
no admission, provider freshness, public facts basis or edit authority.
"""
from dataclasses import dataclass, replace

from .authored_sites import AuthoredIndexError, _fail, _span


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
        self.source_name = identity[1] if identity is not None and identity[0] == source else None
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
                if (not isinstance(lineage, Lineage) or lineage.function != fi
                        or id(node) in seen_nodes):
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
        return Ledger(self.source, self.source_name, tuple(self.functions), tuple(self.declarations),
                      tuple(self.entries), tuple(nodes), tuple(bindings),
                      tuple(sorted(resolutions.items())), tuple(sorted(entries.items())),
                      tuple(sorted(functions)), tuple(self.raw_inventory), tuple(self.scopes))
