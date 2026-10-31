"""Explicit-input lexical source elaboration and its isolated research control.

Parsing is provider-independent. Checked selectors and calls elaborate to the
qualified operation-tree plan, followed by ordinary Core admission at execution.
"""
from dataclasses import dataclass

from .model import MAX_DOMAIN, fail
from .parser import Parser
from .operation_calls import Slot, project
from .operation_literals import specialize
from .operation_trees import InputPlanError, derive, emit_private


@dataclass(frozen=True)
class Source:
    module: str
    name: object
    target: object
    inputs: tuple
    literals: dict
    arms: dict
    start: object
    end: object


@dataclass
class LexicalProbe:
    source: Source
    library: object
    plan: object
    positions: dict
    dependencies: list

    def contract(self):
        return dict(public=False, experimental=True, source_form='explicit-input lexical control',
            source_target=self.source.target.text, bound_literals=self.source.literals,
            extra_inputs=[{k: v for k, v in item.items() if k != 'token'} for item in self.source.inputs],
            result_fields=list(self.plan.result_words), roles=[vars(f) for f in self.plan.boundary.formals],
            ordinary_exits={edge: list(self.plan.boundary.roles(edge)) for edge in ('ok', 'err')},
            resolved_calls=self.dependencies,
            limits='Private source experiment; no public admission, stored outcome, provider-behavior freshness or host grant.')

    def emit(self):
        origins = {}
        body = emit_private(self.plan, self.source.name.text, origins=origins)
        prefix = 'import storage\nimport ' + self.library.import_path + '\n\n'
        rows = []
        for line, path in origins.items():
            # Every generated instruction has an explicit authored origin,
            # including synthetic cleanup of initial literal operands.
            token = self.positions[path]
            rows.append(dict(core_line=line + prefix.count('\n'), line=token.line, column=token.column,
                             **({'source': token.source} if token.source else {})))
        return prefix + body, rows

    def locations(self):
        def at(token):
            return dict(line=token.line, column=token.column,
                        **({'source': token.source} if token.source else {}))
        return dict(inputs=[dict(name=item['name'], **at(item['token'])) for item in self.source.inputs],
                    calls=[dict(path=item['path'], operation=item['operation'],
                                **at(self.positions[tuple(item['path'])])) for item in self.dependencies])


def parse(text, *, source_name=None):
    p = Parser(text, allow_imports=True, source_name=source_name)
    p.take('module'); module = p.reference().text; p.take(';'); name = p.name()
    source = parse_declaration(p, module, name)
    if p.token.text != '<eof>': fail('S_LEX_SCOPE', 'one private lexical declaration is supported', p.token)
    return source


def parse_declaration(p, module, name, *, start=None):
    """Consume one declaration from a module's existing provider-free token stream."""
    p.take('('); inputs, names = [], set()
    if p.token.text != ')':
        while True:
            local = p.name()
            if local.text in names: fail('S_DUPLICATE', 'duplicate incoming role', local)
            names.add(local.text); p.take(':'); selector = p.reference()
            parts = selector.text.split('.')
            if len(parts) != 2: fail('S_LEX_INPUT', 'select an incoming operation.formal', selector)
            p.take('('); anchor = p.name(); p.take(')')
            inputs.append(dict(name=local.text, operation=parts[0], formal=parts[1],
                               anchor=anchor.text, token=local))
            if len(inputs) > 256: fail('S_LIMIT', 'at most 256 incoming roles', local)
            if not p.accept(','): break
    p.take(')'); p.take('='); target = p.reference()
    if len(target.text.split('.')) != 2 or not target.text.startswith('core.'):
        fail('S_LEX_SCOPE', 'select the initial operation in one checked Core provider', target)
    p.take('('); literals = {}
    if p.token.text != ')':
        while True:
            formal = p.name(); p.take(':'); value = p.integer()
            if formal.text in literals: fail('S_DUPLICATE', 'duplicate initial literal', formal)
            if not 0 <= value <= MAX_DOMAIN: fail('S_LEX_WORD', 'literal exceeds the Surface numeric bound', formal)
            literals[formal.text] = value
            if not p.accept(','): break
    p.take(')'); authored = 0

    def call(token):
        p.take('('); bindings = {}
        if p.token.text != ')':
            while True:
                formal = p.name(); p.take(':'); actual = p.name()
                if formal.text in bindings: fail('S_DUPLICATE', 'duplicate explicit callee binding', formal)
                bindings[formal.text] = actual.text
                if not p.accept(','): break
        p.take(')')
        return dict(kind='call', token=token, bindings=bindings)

    def block(depth):
        nonlocal authored
        if depth > 32: fail('S_LIMIT', 'nested call depth must not exceed 32', p.token)
        p.take('{'); token = p.token; authored += 1
        if authored > 256: fail('S_LIMIT', 'at most 256 authored actions', token)
        if p.accept('return'):
            if p.token.text in ('ok', 'err'):
                edge = p.take().text; p.take('('); roles = []
                if p.token.text != ')':
                    while True:
                        roles.append(p.name().text)
                        if not p.accept(','): break
                p.take(')'); p.take(';'); action = dict(kind='return', token=token, edge=edge, roles=roles)
            else:
                action = call(p.reference()); action['kind'] = 'forward'; p.take(';')
        else:
            if p.token.text in ('}', '<eof>'): fail('S_LEX_SCOPE', 'a body needs a terminal call or return', p.token)
            action = call(p.reference()); action['ok'] = block(depth + 1)
            if not p.accept('else'): fail('S_LEX_POLICY', 'a call requires both ordinary continuations', action['token'])
            action['err'] = block(depth + 1)
        if p.token.text != '}': fail('S_LEX_SCOPE', 'calls and returns terminate their sequence', p.token)
        p.take('}'); return action

    arms = dict(ok=block(0))
    if not p.accept('else'): fail('S_LEX_POLICY', 'the initial operation requires both continuations', target)
    arms['err'] = block(0)
    return Source(module, name, target, tuple(inputs), literals, arms,
                  name if start is None else start, p.tokens[p.pos - 1])


def elaborate(source, library):
    def operation(token, initial=False):
        parts = token.text.split('.')
        if len(parts) == 1 and not initial:
            if token.text == source.name.text:
                fail('S_LEX_SCOPE', 'qualify a provider operation matching the private entry', token)
            parts = ['core', token.text]
        if library is None or len(parts) != 2 or parts[0] != 'core':
            fail('S_LEX_SCOPE', 'use the one checked Core provider', token)
        try: return project(library, parts[1])
        except ValueError as error: fail('S_LEX_BIND', str(error), token)

    initial = operation(source.target, True)
    if source.name.text == 'core' or 'surface_' + source.name.text in library.names | {'surface_export'}:
        fail('S_LEX_SCOPE', 'private entry collides with the provider or a reserved entry', source.name)
    extra = [{k: v for k, v in item.items() if k != 'token'} for item in source.inputs]
    try:
        if set(source.literals) != {f.name for f in initial.formals if f.core_type == 'word'}:
            raise ValueError('bind every initial word role and no resource role')
        selected = specialize(initial, source.literals)
        # Reuse the qualified input projection, without a synthetic provider or
        # emitted wrapper. This temporary identity plan only describes frames.
        identity = {edge: [{'return': edge, 'roles': [n for n in selected.boundary.roles(edge)
            if n != initial.root] + [item['name'] for item in extra]}] for edge in ('ok', 'err')}
        seed = derive(library, initial.procedure, identity, literals=source.literals, extra_inputs=extra)
    except ValueError as error:
        token = source.inputs[error.index]['token'] if isinstance(error, InputPlanError) else source.target
        fail('S_LIMIT' if '256' in str(error) else 'S_LEX_INPUT', str(error), token)
    slots = {s.name: s for s in seed.slots}; root = slots[initial.root]
    seed_names = frozenset(slots); hidden = frozenset(source.literals)
    entry = frozenset(slots[n] for n in seed.boundary.roles('entry'))
    # Initial call and both literal-cleanup edges belong to the initial selector.
    positions = {path: source.target for path in ((), ('ok',), ('err',))}
    returned, previous, dependencies = {}, {}, []

    def declare(name, kind, anchor, token):
        if name in hidden: fail('S_LEX_BIND', 'cannot capture a hidden literal operand', token)
        if name not in slots: slots[name] = Slot(name, kind, anchor)
        field = slots[name]
        if field.core_type != kind or field.anchor is not anchor:
            fail('S_LEX_BIND', 'frame type or exact anchor differs for ' + name, token)
        if len(slots) > 256: fail('S_LIMIT', 'at most 256 frame slots', token)
        return field

    def finish(edge, names, live, token, path):
        positions[path] = token
        if len(names) != len(set(names)) or set(names) != {s.name for s in live if s is not root}:
            fail('S_LEX_RETURN', 'return every live nonroot role exactly once', token)
        membership = frozenset(live)
        if edge in returned and returned[edge] != membership:
            earlier = previous[edge]
            fail('S_LEX_RETURN', f'outer {edge} frame differs from return at {earlier.line}:{earlier.column}', token)
        returned[edge] = membership; previous.setdefault(edge, token)
        return [{'return': edge, 'roles': list(names)}]

    def dependency(callee, binding, live, after, path, literals=None):
        dependencies.append(dict(path=list(path), operation=callee.procedure,
            bindings=[dict(formal=f.name, actual=binding[f.name].name, core_type=f.core_type,
                anchor=binding[f.name].anchor.name if binding[f.name].anchor else None,
                entry=f.entry, ok=f.ok, err=f.err) for f in callee.formals],
            bound_literals={} if literals is None else dict(literals),
            ambient_before=sorted(s.name for s in live - frozenset(binding.values())),
            ordinary_exits={edge: sorted(s.name for s in state) for edge, state in after.items()}))

    def lower(action, live, path):
        token = action['token']; positions[path] = token
        if action['kind'] == 'return': return finish(action['edge'], action['roles'], live, token, path)
        callee = operation(token); explicit = action['bindings']; binding = {}
        if not set(explicit) <= {f.name for f in callee.formals}:
            fail('S_LEX_BIND', 'unknown explicit callee formal', token)
        for formal in callee.formals:
            anchor = root if formal.anchor else None
            if formal.name == callee.root:
                if explicit.get(formal.name, root.name) != root.name:
                    fail('S_LEX_BIND', 'calls retain the exact initial root', token)
                slot = root
            elif formal.name in explicit:
                name = explicit[formal.name]
                if formal.entry and name not in slots:
                    fail('S_LEX_BIND', 'cannot invent an incoming role: ' + name, token)
                slot = declare(name, formal.core_type, anchor, token)
            elif formal.entry:
                if formal.core_type == 'word': fail('S_LEX_BIND', 'word inputs need explicit bindings', token)
                matches = [s for s in live if s.core_type == formal.core_type and s.anchor is anchor]
                if len(matches) != 1: fail('S_LEX_BIND', 'omitted input needs one live exact type and anchor', token)
                slot = matches[0]
            else:
                slot = declare(formal.name, formal.core_type, anchor, token)
            binding[formal.name] = slot
        try:
            bound = callee.bind(binding)
            after = {edge: bound.advance(live, edge) for edge in ('ok', 'err')}
        except ValueError as error: fail('S_LEX_BIND', str(error), token)
        dependency(callee, binding, live, after, path)
        child = dict(call=callee.procedure, actuals={k: s.name for k, s in binding.items()})
        for edge in ('ok', 'err'):
            positions[path + (edge,)] = token
            if action['kind'] == 'forward':
                child[edge] = finish(edge, sorted(s.name for s in after[edge] if s is not root),
                                     after[edge], token, path + (edge, 0))
            else: child[edge] = lower(action[edge], after[edge], path + (edge, 0))
        return [child]

    first = selected.bind({f.name: slots[f.name] for f in selected.boundary.formals})
    after = {edge: first.advance(entry, edge) for edge in ('ok', 'err')}
    dependency(initial, {f.name: slots[f.name] for f in initial.formals}, entry, after, (), source.literals)
    arms = {edge: lower(source.arms[edge], after[edge], (edge, 0)) for edge in ('ok', 'err')}
    results = sorted({s.name for frame in returned.values() for s in frame
                      if s.core_type == 'word' and s.name not in seed_names})
    try:
        plan = derive(library, initial.procedure, arms, literals=source.literals,
                      extra_inputs=extra, result_words=results)
    except ValueError as error:
        fail('S_LIMIT' if '256' in str(error) or 'depth' in str(error) else 'S_LEX_PLAN', str(error), source.name)
    return LexicalProbe(source, library, plan, positions, dependencies)


def probe(text, library, *, source_name=None):
    return elaborate(parse(text, source_name=source_name), library)
