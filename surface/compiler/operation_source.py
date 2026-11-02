"""Bounded nested-operation elaboration and isolated source controls.

Parsing needs no provider. Elaboration selects only complete checked roles and
then delegates final frame admission to operation_trees. Emitted Core still
requires ordinary Core admission and independent behavior qualification.
"""
from dataclasses import dataclass

from .model import MAX_DOMAIN, Diagnostic, fail
from .parser import Parser
from .operation_calls import Slot, project
from .operation_literals import specialize
from .operation_trees import derive, emit_private


class FrameMismatch(Diagnostic):
    """Repair context with typed facts and no implicit cleanup advice."""
    def __init__(self, token, previous, edge, earlier, current):
        super().__init__('S_TREE_RETURN', 'outer exit leaves must return the same complete frame', token)
        def roles(slots):
            return [dict(name=s.name, core_type=s.core_type, anchor=s.anchor.name if s.anchor else None)
                    for s in sorted(slots, key=lambda s: s.name)]
        self.details = dict(kind='outer-exit-frame-mismatch', exit=edge,
            previous_return=dict(line=previous.line, column=previous.column,
                                 **({'source': previous.source} if previous.source else {})),
            only_previous=roles(earlier-current), only_here=roles(current-earlier))

    def record(self):
        return {**super().record(), 'details': self.details}


@dataclass(frozen=True)
class ParsedTree:
    module: str
    name: object
    target: object
    arms: dict
    names: frozenset
    result_words: tuple
    result_mode: str
    literals: tuple = ()


@dataclass
class TreeProbe:
    parsed: ParsedTree
    library: object
    plan: object
    positions: dict
    identity_edges: tuple

    def contract(self):
        boundary = self.plan.boundary
        return dict(public=False, experimental=True, source_form=self.parsed.result_mode,
            source_target=self.parsed.target.text, bound_literals=dict(self.plan.literals),
            result_fields=list(self.plan.result_words) if self.parsed.result_mode != 'positional-control' else [],
            roles=[dict(name=f.name, core_type=f.core_type, anchor=f.anchor,
                        entry=f.entry, ok=f.ok, err=f.err) for f in boundary.formals],
            ordinary_exits={edge:list(boundary.roles(edge)) for edge in ('ok','err')},
            identity_forwarded_exits=list(self.identity_edges),
            raw_words='private Core words; no Surface arithmetic or numeric-domain conversion',
            transport='private flat Core exits; no stored product or host grant')

    def emit(self):
        origins = {}
        body = emit_private(self.plan, self.parsed.name.text, origins=origins)
        prefix = 'import '+self.library.import_path+'\n\n'
        rows = []
        for line, path in origins.items():
            token = self.positions.get(path, self.parsed.name)
            rows.append(dict(core_line=line+prefix.count('\n'), line=token.line, column=token.column,
                             **({'source': token.source} if token.source else {})))
        return prefix+body, rows


def parse(source, *, source_name=None, result_mode='named'):
    """Parse one finite candidate without consulting any library metadata."""
    if result_mode not in ('named', 'canonical-row', 'scoped-row', 'positional-control'):
        raise ValueError('select an explicit operation-source research mode')
    p = Parser(source, allow_imports=True, source_name=source_name)
    p.take('module'); module = p.reference().text; p.take(';')
    if p.token.text in ('pub', 'import', 'domain', 'resource', 'sum'):
        fail('S_TREE_SCOPE', 'the experiment accepts one private operation declaration', p.token)
    name = p.name(); results = []
    if p.accept('->'):
        if result_mode != 'named':
            fail('S_TREE_SCOPE', 'an explicit header requires the named-result control mode', name)
        p.take('(')
        if p.token.text == ')':
            fail('S_TREE_SCOPE', 'a result header needs at least one word destination', p.token)
        while True:
            result = p.name()
            if result.text in {r.text for r in results}:
                fail('S_DUPLICATE', 'duplicate result destination', result)
            results.append(result)
            if len(results) > 256:
                fail('S_LIMIT', 'at most 256 frame slots are supported', result)
            if not p.accept(','): break
        p.take(')')
    p.take('='); target = p.reference()
    count = 0

    def raw_word():
        token = p.token
        try:
            value = p.integer()
        except Diagnostic:
            fail('S_TREE_WORD', 'use an unsigned literal within 0..4294967295', token)
        if not 0 <= value <= MAX_DOMAIN:
            fail('S_TREE_WORD', 'authored word literals retain the Surface numeric bound', token)
        return value

    p.take('('); literals = {}
    if p.token.text != ')':
        if result_mode != 'scoped-row':
            fail('S_TREE_SCOPE', 'initial role bindings need a separate profile', target)
        while True:
            formal = p.name(); p.take(':')
            if formal.text in literals:
                fail('S_DUPLICATE', 'duplicate literal-bound role', formal)
            literals[formal.text] = raw_word()
            if p.token.text not in (',', ')'):
                fail('S_TREE_WORD', 'provider bindings are literals, not expressions', p.token)
            if not p.accept(','): break
    p.take(')')

    def block(depth):
        nonlocal count
        if depth > 32:
            fail('S_LIMIT', 'nested call depth must not exceed 32', p.token)
        p.take('{'); actions = []
        while p.token.text != '}':
            token = p.token
            if token.text == '<eof>':
                fail('S_SYNTAX', 'expected a closing brace', token)
            if actions and actions[-1]['kind'] in ('call', 'return'):
                fail('S_TREE_SCOPE', 'calls and returns terminate their sequence', token)
            count += 1
            if count > 256:
                fail('S_LIMIT', 'at most 256 authored actions are supported', token)
            if p.accept('return'):
                p.take('('); values = []
                if p.token.text != ')':
                    while True:
                        origin = p.token
                        destination = None
                        if p.tokens[p.pos+1].text == ':':
                            destination = p.name(); p.take(':'); origin = p.token
                            if result_mode == 'positional-control':
                                fail('S_TREE_SCOPE', 'named values are outside the positional research control', destination)
                        value = raw_word() if origin.text[0].isdigit() or origin.text == '-' else p.name().text
                        values.append((value, origin, destination))
                        if p.token.text not in (',', ')'):
                            fail('S_TREE_SCOPE', 'return literal words or named roles, not expressions', p.token)
                        if not p.accept(','): break
                p.take(')'); p.take(';')
                action = dict(kind='return', token=token, values=tuple(values))
            elif p.token.text == 'drop' and p.tokens[p.pos+1].text == '(':
                p.take(); p.take('('); role = p.name(); p.take(')'); p.take(';')
                action = dict(kind='drop', token=token, role=role.text)
            elif result_mode == 'scoped-row' and p.token.text == 'exchange' and p.tokens[p.pos+1].text == '(':
                p.take(); p.take('('); role = p.name(); p.take(','); index = raw_word()
                if p.token.text != ',':
                    fail('S_TREE_WORD', 'exchange index must be a literal', p.token)
                p.take(','); value = p.name(); p.take(')')
                if not p.accept('else') or not p.accept('{') or not p.accept('}'):
                    fail('S_TREE_POLICY', 'exchange requires an explicit empty refusal block: else {}', token)
                action = dict(kind='exchange', token=token, role=role.text, index=index, word=value.text)
            else:
                local = p.reference()
                if p.accept(':='):
                    if '.' in local.text:
                        fail('S_TREE_SCOPE', 'a local binding needs a plain name', local)
                    value = raw_word()
                    if p.token.text != ';':
                        fail('S_TREE_SCOPE', 'word initializers cannot contain expressions', p.token)
                    p.take(';'); action = dict(kind='set', token=local, name=local.text, value=value)
                else:
                    p.take('('); bindings = {}
                    if p.token.text != ')':
                        while True:
                            formal = p.name(); p.take(':'); actual = p.name()
                            if formal.text in bindings:
                                fail('S_DUPLICATE', 'duplicate explicit role binding', formal)
                            bindings[formal.text] = actual.text
                            if not p.accept(','): break
                    p.take(')'); policy = p.take() if p.token.text == 'both' else None
                    good = block(depth+1)
                    if policy:
                        if p.token.text == 'else':
                            fail('S_TREE_POLICY', 'both already supplies each ordinary continuation', p.token)
                        bad = good
                    else:
                        if not p.accept('else'):
                            fail('S_TREE_POLICY', 'nested calls require both continuations or explicit both', local)
                        bad = block(depth+1)
                    action = dict(kind='call', token=local, bindings=bindings,
                                  ok=good, err=bad, policy=policy)
            actions.append(action)
        end = p.take('}')
        if not actions or actions[-1]['kind'] not in ('call', 'return'):
            fail('S_TREE_SCOPE', 'each body needs a terminal call or return', end)
        return tuple(actions)

    arms = {}
    if p.token.text == '{': arms['ok'] = block(0)
    if p.accept('else'): arms['err'] = block(0)
    if not arms: fail('S_TREE_SCOPE', 'supply an initial continuation body', p.token)
    if result_mode in ('canonical-row', 'scoped-row'):
        results = collect_result_words(arms)
    if results and 'ok' not in arms:
        fail('S_TREE_SCOPE', 'declared success results require a success body', name)
    if p.token.text != '<eof>': fail('S_TREE_SCOPE', 'the experiment accepts one declaration', p.token)
    return ParsedTree(module, name, target, arms, frozenset(t.text for t in p.tokens),
                      tuple(results), result_mode, tuple(literals.items()))



def collect_result_words(arms):
    """Canonical interface fields; shared both syntax is traversed only once."""
    labels, visited = {}, set()

    def collect(actions):
        if id(actions) in visited: return
        visited.add(id(actions))
        for action in actions:
            if action['kind'] == 'return':
                for _, _, label in action['values']:
                    if label is not None: labels.setdefault(label.text, label)
            elif action['kind'] == 'call':
                collect(action['ok']); collect(action['err'])

    collect(arms.get('ok', ()))
    return [labels[name] for name in sorted(labels)]


def from_branches(module, name, target, literals, branches):
    """Adapt the opt-in shared parser AST, without querying a provider again."""
    if branches.tree_arms is None:
        raise ValueError('parse with the internal nested flag before adapting branches')
    return ParsedTree(module, name, target, branches.tree_arms,
                      branches.tree_names | {name.text, target.text},
                      tuple(collect_result_words(branches.tree_arms)), 'scoped-row',
                      tuple(literals.items()))


def elaborate(parsed, library):
    """Resolve omitted roles uniquely by closed type and exact root identity."""
    def operation(token, *, nested=False):
        parts = token.text.split('.')
        if nested and parsed.result_mode == 'scoped-row' and len(parts) == 1:
            if token.text == parsed.name.text:
                fail('S_TREE_SCOPE', 'qualify a provider call that matches the private entry name', token)
            parts = ['core', token.text]
        if library is None or len(parts) != 2 or parts[0] != 'core':
            fail('S_TREE_SCOPE', 'select an operation in the checked Core provider', token)
        try:
            return project(library, parts[1])
        except ValueError as error:
            fail('S_TREE_BIND', str(error), token)

    initial = operation(parsed.target)
    if parsed.name.text == 'core' or 'surface_'+parsed.name.text in {'surface_export', *library.names}:
        fail('S_TREE_SCOPE', 'private entry collides with the provider or a reserved entry', parsed.name)
    if parsed.result_mode != 'scoped-row' and any(f.core_type == 'word' for f in initial.formals):
        fail('S_TREE_SCOPE', 'initial word bindings need a separate profile', parsed.target)
    try:
        literals = dict(parsed.literals)
        if set(literals) != {f.name for f in initial.formals if f.core_type == 'word'}:
            raise ValueError('bind every initial word role and no resource role')
        selected = specialize(initial, literals)
    except ValueError as error:
        fail('S_TREE_BIND', str(error), parsed.target)
    hidden = set(literals)
    root = Slot(initial.root, 'slice<word>')
    slots = {root.name: root}
    for f in initial.formals:
        if f.name != root.name:
            slots[f.name] = Slot(f.name, f.core_type, root if f.anchor else None)
    initial_names = frozenset(slots)
    named = parsed.result_mode != 'positional-control'
    result_names = {t.text for t in parsed.result_words}
    for token in parsed.result_words:
        if token.text in initial_names:
            fail('S_TREE_BIND', 'result destination cannot shadow a provider role', token)
        slots[token.text] = Slot(token.text, 'word')
    if len(slots) > 256:
        fail('S_LIMIT', 'at most 256 frame slots are supported', parsed.name)
    reserved = set(parsed.names) | {f['name'] for proc in library.interface['procedures'] for f in proc['formals']}
    results = {i: slots[t.text] for i, t in enumerate(parsed.result_words)}
    positions, returned, returned_at = {(): parsed.target}, {}, {}
    identity = tuple(edge for edge in ('ok', 'err') if edge not in parsed.arms)
    # Omitted arms generate real returns and share the expanded-work budget.
    expanded = len(identity)

    def declare(name, kind, anchor=None):
        if name in hidden:
            raise ValueError('cannot capture hidden provider operand '+name)
        if name not in slots: slots[name] = Slot(name, kind, anchor)
        slot = slots[name]
        if slot.core_type != kind or slot.anchor is not anchor:
            raise ValueError(name+': fixed frame type or exact anchor differs')
        if len(slots) > 256: raise ValueError('at most 256 frame slots are supported')
        return slot

    def result_at(index):
        if index not in results:
            name = 'result_'+str(index)
            while name in reserved: name = '_'+name
            reserved.add(name); results[index] = declare(name, 'word')
        return results[index]

    def sequence(actions, incoming, edge, path):
        live = set(incoming); lowered = []

        def add(action, token):
            nonlocal expanded
            expanded += 1
            if expanded > 256:
                fail('S_LIMIT', 'expanded continuations exceed 256 actions', token)
            positions[path+(len(lowered),)] = token
            lowered.append(action)

        for action in actions:
            token = action['token']
            code = 'S_TREE_RETURN' if action['kind'] == 'return' else 'S_TREE_BIND'
            try:
                if action['kind'] == 'set':
                    slot = declare(action['name'], 'word')
                    if slot.name in initial_names | result_names or slot in live:
                        raise ValueError('a local cannot shadow a provider role or live slot')
                    live.add(slot); add(dict(set=slot.name, value=action['value']), token)
                elif action['kind'] == 'drop':
                    slot = slots.get(action['role'])
                    if slot not in live or slot.core_type not in ('word', 'buffer<word>'):
                        raise ValueError('drop requires a live word or word buffer')
                    live.remove(slot); add(dict(drop=slot.name), token)
                elif action['kind'] == 'return':
                    names, bound_results = [], set()
                    for index, (value, origin, destination) in enumerate(action['values']):
                        if named and destination is not None:
                            name = destination.text
                            if edge != 'ok' or name not in result_names or name in bound_results:
                                fail(code, 'bind each declared success result exactly once', destination)
                            target = slots[name]
                            if target in live:
                                fail(code, 'result destination is already occupied', destination)
                            if isinstance(value, int):
                                add(dict(set=target.name, value=value), origin)
                            else:
                                source = slots.get(value)
                                if source not in live or source.core_type != 'word' or source in results.values():
                                    fail(code, 'named result requires a live source word', origin)
                                live.remove(source)
                                add(dict(move=source.name, to=target.name), origin)
                            live.add(target); bound_results.add(name); slot = target
                        elif named:
                            if isinstance(value, int):
                                fail(code, 'a literal requires a declared named result', origin)
                            slot = slots.get(value)
                            if slot not in live or slot is root:
                                fail(code, 'return requires a live nonroot role', origin)
                            if result_names and slot.core_type == 'word':
                                fail(code, 'word results require named bindings', origin)
                        elif isinstance(value, int):
                            slot = result_at(index)
                            if slot in live: raise ValueError('result destination is already occupied')
                            live.add(slot); add(dict(set=slot.name, value=value), origin)
                        else:
                            slot = slots.get(value)
                            if slot not in live or slot is root:
                                fail(code, 'return requires a live nonroot role', origin)
                            if slot.core_type == 'word':
                                target = result_at(index)
                                if target in live: raise ValueError('result destination is already occupied')
                                live.remove(slot); live.add(target)
                                add(dict(move=slot.name, to=target.name), origin); slot = target
                        names.append(slot.name)
                    if named and edge == 'ok' and bound_results != result_names:
                        raise ValueError('return must bind every declared success result')
                    if len(names) != len(set(names)) or set(names) != {s.name for s in live if s is not root}:
                        raise ValueError('return must retain every live duty and no unavailable role')
                    membership = frozenset(live)
                    if edge in returned and returned[edge] != membership:
                        raise FrameMismatch(token, returned_at[edge], edge, returned[edge], membership)
                    returned[edge] = membership
                    returned_at.setdefault(edge, token)
                    add(dict(return_=edge, roles=names), token)
                    lowered[-1]['return'] = lowered[-1].pop('return_')
                elif action['kind'] == 'exchange':
                    buffer, scalar = slots.get(action['role']), slots.get(action['word'])
                    if (buffer not in live or scalar not in live or buffer.core_type != 'buffer<word>'
                            or scalar.core_type != 'word'):
                        raise ValueError('exchange requires a live word buffer and live word')
                    add(dict(exchange=buffer.name, index=action['index'], word=scalar.name,
                             refusal='continue'), token)
                else:
                    callee = operation(token, nested=True); explicit = action['bindings']
                    if not set(explicit) <= {f.name for f in callee.formals}:
                        raise ValueError('unknown explicit callee formal')
                    binding = {}
                    for field in callee.formals:
                        anchor = root if field.anchor else None
                        if field.name == callee.root:
                            if field.name in explicit and explicit[field.name] != root.name:
                                raise ValueError('nested calls must retain the same exact root')
                            slot = root
                        elif field.name in explicit:
                            name = explicit[field.name]
                            if field.entry and name not in slots:
                                raise ValueError('cannot invent an incoming role: '+name)
                            slot = declare(name, field.core_type, anchor)
                        elif field.entry:
                            if named and field.core_type == 'word':
                                raise ValueError(field.name+': word inputs require explicit bindings')
                            matches = [s for s in live if s.core_type == field.core_type and s.anchor is anchor]
                            if len(matches) != 1:
                                raise ValueError(field.name+': omitted input requires exactly one matching live role')
                            slot = matches[0]
                        else:
                            slot = declare(field.name, field.core_type, anchor)
                        if slot.name in result_names:
                            raise ValueError('result destinations can only be populated by named return bindings')
                        binding[field.name] = slot
                    bound = callee.bind(binding)
                    good, bad = bound.advance(live, 'ok'), bound.advance(live, 'err')
                    if action['policy'] and good != bad:
                        fail('S_TREE_POLICY', 'both requires identical complete post-call frames', action['policy'])
                    callpath = path+(len(lowered),)
                    child = dict(call=callee.procedure, actuals={k:s.name for k,s in binding.items()})
                    for outcome, after in (('ok', good), ('err', bad)):
                        positions[callpath+(outcome,)] = token
                        child[outcome] = sequence(action[outcome], after, edge, callpath+(outcome,))
                    add(child, token)
            except ValueError as error:
                fail(code, str(error), token)
        return lowered

    bound = selected.bind({f.name: slots[f.name] for f in selected.boundary.formals})
    entry = frozenset(slots[n] for n in selected.boundary.roles('entry'))
    arms = {}
    for edge in ('ok', 'err'):
        after = bound.advance(entry, edge); positions[(edge,)] = parsed.target
        if edge in parsed.arms:
            arms[edge] = sequence(parsed.arms[edge], after, edge, (edge,))
        else:
            arms[edge] = [{'return': edge, 'roles': [n for n in selected.boundary.roles(edge) if n != root.name]}]
            positions[(edge, 0)] = parsed.target
    try:
        plan = derive(library, initial.procedure, arms,
                      result_words=[results[i].name for i in sorted(results)],
                      local_words_first=named, literals=literals)
    except ValueError as error:
        fail('S_TREE_PLAN', str(error), parsed.name)
    return TreeProbe(parsed, library, plan, positions, identity)


def probe(source, library, *, source_name=None, result_mode='named'):
    return elaborate(parse(source, source_name=source_name, result_mode=result_mode), library)
