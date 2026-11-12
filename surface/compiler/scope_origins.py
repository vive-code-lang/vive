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
    part: str | tuple | None = None

    def copy_to(self, target):
        target._scope_origin = self
        return target

    def synthetic(self, role, *, declarations=(), part=None):
        return Lineage(self.function, None, declarations=declarations,
                       role=role, anchor=self.raw if self.raw is not None else self.anchor, part=part)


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
class Raw:
    kind: str
    lineage: Lineage
    parent: int | None
    slot: tuple
    token: tuple
    value: object
    constructor: str | None


def _syntax_edges(body):
    """Immediate parent/local slot, without retaining full paths or recursing."""
    from .model import Node
    pending = [(body, None, ('body',))]
    while pending:
        value, parent, slot = pending.pop()
        if isinstance(value, Node):
            yield value, parent, slot
            pending.extend(((value.value, value, ('value',)), (value.children, value, ('children',))))
        elif isinstance(value, list):
            pending.extend((child, parent, (*slot, index)) for index, child in reversed(tuple(enumerate(value))))


def _syntax_value(node):
    if node.kind in ('arm', 'pattern_bind', 'failure_scope'):
        return tuple(token.text for token in node.value)
    if node.kind in ('match', 'owner_match', 'transition_match'):
        return None
    value = node.value
    if value is None or type(value) in (str, int, bool):
        return value
    # Closed source annotations are represented as primitives, never Type refs.
    return ('annotation', str(value))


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
                or getattr(parsed, 'records', {})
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
            if any(n.kind in ('for', 'while', 'record_bind') for n in nodes):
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
                self.raw_inventory.append(None)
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
            for node, parent, slot in _syntax_edges(fn.body):
                lineage = _node_lineage(node)
                self.raw_inventory[lineage.raw] = Raw(node.kind, lineage,
                    None if parent is None else _node_lineage(parent).raw, slot,
                    (node.token.text, node.token.line, node.token.column),
                    _syntax_value(node), node.constructor)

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

    def _validate_relations(self, checked, functions, nodes, resolutions):
        """Project the existing finite rewrites onto raw parent/local-slot rows.

        Every raw Node has one retained/transformed counterpart or one exact
        wrapper elision. Generated parts have concrete parents/slots; a role
        label or a borrowed same-function anchor supplies neither relation.
        """
        def key(node):
            mark = _node_lineage(node)
            if mark.role is None:
                return ('raw', mark.raw)
            part = mark.part
            if not (type(part) is str or type(part) is tuple and len(part) == 2
                    and type(part[0]) is int and type(part[1]) is str):
                _fail('correspondence', 'synthetic allocation has no explicit part')
            return ('synthetic', mark.anchor, mark.role, part)

        def synthetic(anchor, role, part):
            return ('synthetic', anchor, role, part)

        actual, locations, retained = {}, {}, {}
        for _, node, mark in nodes:
            identity = key(node)
            if identity in actual:
                _fail('correspondence', 'duplicate final allocation part')
            actual[identity] = node
            raw = mark.raw if mark.role is None else mark.anchor if mark.role == 'primary-error' else None
            if raw is not None:
                if raw in retained:
                    _fail('correspondence', 'raw syntax has multiple final counterparts')
                retained[raw] = identity
        for fi, function in functions:
            for node, parent, slot in _syntax_edges(function.body):
                locations[key(node)] = (('function', fi) if parent is None else key(parent), slot)
        raw_children = {(row.parent, row.slot): index for index, row in enumerate(self.raw_inventory)
                        if row.parent is not None}

        def child(parent, slot):
            found = raw_children.get((parent, slot))
            if found is None:
                _fail('correspondence', 'rewrite lost its exact raw child')
            return found

        elisions = {}
        for raw, identity in retained.items():
            row, node = self.raw_inventory[raw], actual[identity]
            if identity[0] == 'synthetic':
                wrapper = child(raw, ('children', 0))
                wrapped = self.raw_inventory[wrapper]
                if row.kind != 'return' or wrapped.kind != 'call' or wrapped.value != 'Err':
                    _fail('correspondence', 'primary-error rewrite has no exact Err wrapper')
                child(wrapper, ('children', 0))
                elisions[wrapper] = identity
            elif row.kind in ('bind', 'assign') and node.kind == 'match':
                wrapper = child(raw, ('children', 0))
                if self.raw_inventory[wrapper].kind != 'propagate':
                    _fail('correspondence', 'routing rewrite has no exact propagation wrapper')
                child(wrapper, ('children', 0))
                elisions[wrapper] = identity
        if set(retained).intersection(elisions) or set(retained).union(elisions) != set(range(len(self.raw_inventory))):
            _fail('correspondence', 'retained raw syntax and exact wrapper elisions are incomplete')

        expected = {}
        def put(identity, parent, slot, kinds=None, value=None):
            node = actual.get(identity)
            if node is None or identity in expected:
                _fail('correspondence', 'missing or duplicate projected allocation')
            if kinds is not None and node.kind not in kinds:
                _fail('correspondence', 'generated part has the wrong concrete form')
            if value is not None and node.value != value:
                _fail('correspondence', 'generated part has the wrong routing value')
            expected[identity] = (parent, slot)
            return node

        def arm(identity, parent, position, tag):
            node = put(identity, parent, ('value', position), ('arm',))
            if node.token.text != tag or len(node.value) != 1 or len(node.binding) != 1:
                _fail('correspondence', 'generated arm lost its exact tag/payload slot')
            return node

        def returned(anchor, role, parent, position, carry, payload_part):
            result = synthetic(anchor, role, 'result')
            returned = synthetic(anchor, role, 'return')
            put(returned, parent, ('children', position), ('return',))
            put(result, returned, ('children', 0), ('result',), 'Err')
            name = put(synthetic(anchor, role, payload_part), result, ('children', 0), ('name',))
            if name.binding is not carry:
                _fail('correspondence', 'generated error payload lost its exact carry Binding')

        marked = {row.lineage.declarations[0]: row for row in self.raw_inventory if row.kind == 'failure_scope'}
        def cleanup(anchor, parent, prefix, position, carry):
            owners = [identity[3][0] for identity in actual if identity[:3] == ('synthetic', anchor, 'cleanup')
                      and type(identity[3]) is tuple and identity[3][1] == 'match']
            if len(owners) != 1 or owners[0] not in marked:
                _fail('correspondence', 'cleanup lost its one marked acquisition declaration')
            owner_key = owners[0]
            source = marked[owner_key]
            if source.lineage.function != self.raw_inventory[anchor].lineage.function:
                _fail('correspondence', 'cleanup crossed its marked acquisition function')
            owner = resolutions[owner_key]
            terminal = checked.resources.get(owner.type.root().name)
            if terminal is None:
                _fail('correspondence', 'cleanup lost its ordinary resource terminal')
            def part(label):
                return synthetic(anchor, 'cleanup', (owner_key, label))
            matched = part('match')
            put(matched, parent, (*prefix, position), ('match', 'owner_match'))
            put(part('call'), matched, ('children', 0), ('call',), terminal.text)
            name = put(part('owner'), part('call'), ('children', 0), ('name',))
            if name.binding is not owner:
                _fail('correspondence', 'cleanup call lost its exact acquired Binding')
            good = arm(part('Ok'), matched, 0, 'Ok')
            bad = arm(part('Err'), matched, 1, 'Err')
            if good.value[0].text != '_' or good.binding[0] is not None or good.children:
                _fail('correspondence', 'cleanup success must discard its one payload')
            if source.value[0] == 'replace':
                assignment = put(part('replace'), part('Err'), ('children', 0), ('assign',))
                caught = put(part('caught'), part('replace'), ('children', 0), ('name',))
                if assignment.binding is not carry or caught.binding is not bad.binding[0]:
                    _fail('correspondence', 'replace cleanup lost its carry/caught Bindings')
            elif source.value[0] != 'keep' or bad.children:
                _fail('correspondence', 'cleanup policy differs from its marked source')
            # Root-block returns use body slots; arm/branch returns use children.
            returned_key = synthetic(anchor, 'cleanup', 'return')
            put(returned_key, parent, (*prefix, position + 1), ('return',))
            result = synthetic(anchor, 'cleanup', 'result')
            put(result, returned_key, ('children', 0), ('result',), 'Err')
            payload = put(synthetic(anchor, 'cleanup', 'carry'), result, ('children', 0), ('name',))
            if payload.binding is not carry:
                _fail('correspondence', 'cleanup return lost its exact primary carry')

        blocks = {}
        for raw, row in enumerate(self.raw_inventory):
            if row.lineage.entry is not None:
                block = (row.lineage.function, row.parent, row.slot[:-1])
                blocks.setdefault(block, []).append(raw)
        for (fi, parent_raw, prefix), statements in blocks.items():
            parent = ('function', fi) if parent_raw is None else retained[parent_raw]
            if parent_raw is not None and self.raw_inventory[parent_raw].kind == 'pattern_bind':
                tag = 'Err' if self.raw_inventory[parent_raw].token[0] == 'Ok' else 'Ok'
                parent, prefix = synthetic(parent_raw, 'pattern-discard', tag), ('children',)
            position = 0
            for raw in sorted(statements, key=lambda index: self.raw_inventory[index].slot[-1]):
                row, identity = self.raw_inventory[raw], retained[raw]
                node = put(identity, parent, (*prefix, position))
                if row.kind == 'failure_scope':
                    good = synthetic(raw, 'acquire-ok', 'Ok')
                    bad = synthetic(raw, 'acquire-err', 'Err')
                    arm(good, identity, 1, 'Ok')
                    refused = arm(bad, identity, 0, 'Err')
                    returned(raw, 'acquire-refusal', bad, 0, refused.binding[0], 'payload')
                    parent, prefix, position = good, ('children',), 0
                elif row.kind == 'pattern_bind':
                    tag = row.token[0]
                    selected = synthetic(raw, 'pattern-selected', tag)
                    discarded = synthetic(raw, 'pattern-discard', 'Err' if tag == 'Ok' else 'Ok')
                    arm(selected, identity, 0 if tag == 'Ok' else 1, tag)
                    arm(discarded, identity, 1 if tag == 'Ok' else 0, 'Err' if tag == 'Ok' else 'Ok')
                    parent, prefix, position = selected, ('children',), 0
                elif identity[0] == 'synthetic':
                    if identity != synthetic(raw, 'primary-error', 'carry'):
                        _fail('correspondence', 'unknown authored-entry replacement')
                    cleanup(raw, parent, prefix, position + 1, node.binding)
                    position += 3
                elif row.kind in ('bind', 'assign') and node.kind == 'match':
                    good = synthetic(raw, 'propagation', 'Ok')
                    bad = synthetic(raw, 'propagation', 'Err')
                    arm(good, identity, 1, 'Ok')
                    refused = arm(bad, identity, 0, 'Err')
                    cleanup(raw, bad, ('children',), 0, refused.binding[0])
                    if row.kind == 'assign':
                        assignment = synthetic(raw, 'propagation', 'assign')
                        put(assignment, good, ('children', 0), ('assign',))
                        put(synthetic(raw, 'propagation', 'value'), assignment, ('children', 0), ('name',))
                    parent, prefix, position = good, ('children',), 1 if row.kind == 'assign' else 0
                else:
                    position += 1
        for raw, identity in retained.items():
            row, node = self.raw_inventory[raw], actual[identity]
            if row.lineage.entry is None:
                parent = elisions.get(row.parent, retained.get(row.parent))
                if parent is None:
                    _fail('correspondence', 'retained expression lost its source parent')
                put(identity, parent, ('children', 0) if row.parent in elisions else row.slot)
            if identity[0] == 'raw' and row.kind not in ('failure_scope', 'pattern_bind'):
                if row.kind in ('bind', 'assign') and node.kind == 'match':
                    continue
                value = (tuple(resolutions[d].name if d is not None else '_' for d in row.lineage.declarations)
                         if row.kind == 'arm' else resolutions[row.lineage.expected[0]].name
                         if row.kind == 'name' else row.value)
                if (_metadata_snapshot(_syntax_value(node)) != _metadata_snapshot(value)
                        or node.constructor != row.constructor
                        or (node.token.line, node.token.column) != row.token[1:]):
                    _fail('correspondence', 'retained authored form/value differs from its raw relation')
        if set(expected) != set(actual) or expected != locations:
            _fail('correspondence', 'final allocations differ from projected concrete parents/slots')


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
                raw_kind, raw_lineage = self.raw_inventory[anchor].kind, self.raw_inventory[anchor].lineage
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
                    expected = raw_lineage.synthetic(lineage.role, declarations=declarations, part=lineage.part)
                    if lineage.role == 'primary-error':
                        if raw_kind != 'return':
                            _fail('correspondence', 'primary error carry lost its return parent')
                        expected = replace(expected, entry=raw_lineage.entry)
                    if lineage != expected:
                        _fail('correspondence', 'synthetic association differs from its captured parent')
                else:
                    expected = (replace(raw_lineage, declarations=()) if raw_kind in
                                ('failure_scope', 'pattern_bind') or raw_kind in ('bind', 'assign') and node.kind == 'match' else raw_lineage)
                    allowed_kind = {'failure_scope': ('match', 'owner_match'),
                                    'pattern_bind': ('match',), 'match': ('match', 'owner_match', 'transition_match'),
                                    'bind': ('bind', 'match'), 'assign': ('assign', 'match'), 'call': ('call', 'convert', 'result')}.get(raw_kind, (raw_kind,))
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
        self._validate_relations(checked, functions, nodes, resolutions)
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
            elif type(item) in (Ledger, Lineage, Raw, Function, Declaration, Entry,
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
