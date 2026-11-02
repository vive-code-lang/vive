"""Parsed operation continuations and standalone experimental body probes."""
from dataclasses import dataclass

from .model import MAX_DOMAIN, Diagnostic, fail
from .parser import Parser, RESERVED
from .operation_calls import project
from .operation_literals import specialize
from .operation_branches import BranchPlanError, derive, emit_private


@dataclass
class BodyProbe:
    module: str
    name: object
    library: object
    plan: object
    positions: dict
    identity_edges: tuple
    syntax: str

    def contract(self):
        boundary = self.plan.boundary
        return dict(public=False, experimental=True, source_form=self.syntax,
            source_target='core.'+self.plan.specialized.operation.procedure,
            bound_literals=dict(self.plan.specialized.literals),
            roles=[dict(name=f.name, core_type=f.core_type, anchor=f.anchor,
                        entry=f.entry, ok=f.ok, err=f.err) for f in boundary.formals],
            ordinary_exits={edge: list(boundary.roles(edge)) for edge in ('ok', 'err')},
            identity_forwarded_exits=list(self.identity_edges),
            raw_words='private Core words; no Surface arithmetic or numeric-domain conversion',
            transport='private flat Core exits; no stored product or host grant')

    def emit(self):
        origins = {}
        body = emit_private(self.plan, self.name.text, origins=origins)
        prefix = 'import '+self.library.import_path+'\n\n'
        mappings = []
        for line, origin in origins.items():
            token = self.positions.get(origin, self.name)
            mappings.append(dict(core_line=line+prefix.count('\n'), line=token.line, column=token.column,
                **({'source': token.source} if token.source else {})))
        return prefix+body, sorted(mappings, key=lambda row: row['core_line'])


@dataclass
class ParsedBranches:
    arms: dict
    positions: dict
    arm_tokens: dict
    syntax: str
    end: object
    has_nested: bool = False
    tree_arms: dict | None = None
    tree_names: frozenset = frozenset()


def raw_word(p):
    token = p.token
    try:
        value = p.integer()
    except Diagnostic:
        fail('S_BODY_WORD', 'use an unsigned literal within 0..4294967295', token)
    if not 0 <= value <= MAX_DOMAIN:
        fail('S_BODY_WORD', 'authored Core-word literals retain the Surface bound 0..4294967295', token)
    return value


def parse_branches(p, name, *, syntax='continuation', allow_nested=False):
    """Parse bodies once without a provider; nested admission stays opt-in."""
    if syntax not in ('explicit', 'continuation'):
        raise ValueError('unknown operation-body source probe')
    if allow_nested and syntax != 'continuation':
        raise ValueError('nested bodies use the direct continuation form')
    arms, positions, arm_tokens, tree_arms = {}, {}, {}, {}
    blocks = []
    has_nested, count, start = False, 0, p.pos

    def parse_actions(path, depth=0):
        nonlocal has_nested, count
        if allow_nested and depth > 32:
            fail('S_LIMIT', 'nested call depth must not exceed 32', p.token)
        p.take('{'); actions, trees, locals_ = [], [], set()
        while p.token.text != '}':
            token = p.token
            count += 1
            if allow_nested and has_nested and count > 256:
                fail('S_LIMIT', 'at most 256 authored actions are supported', token)
            tree = None
            if p.accept('return'):
                p.take('('); names, values = [], []
                if p.token.text != ')':
                    while True:
                        origin = p.token
                        role = p.name(); destination = None
                        if allow_nested and p.accept(':'):
                            has_nested = True; destination = role; origin = p.token
                            value = raw_word(p) if origin.text[0].isdigit() or origin.text == '-' else p.name().text
                        else:
                            value = role.text
                            names.append(value)
                        values.append((value, origin, destination))
                        if p.token.text not in (',', ')'):
                            fail('S_BODY_SCOPE', 'return role names, not expressions or stored products', p.token)
                        if not p.accept(','): break
                p.take(')'); p.take(';')
                action = {'named_return': values} if any(v[2] for v in values) else {'return': names}
                tree = dict(kind='return', token=token, values=tuple(values))
            elif p.token.text == 'drop' and p.tokens[p.pos+1].text == '(':
                p.take('drop')
                p.take('('); role = p.name().text; p.take(')'); p.take(';')
                action = {'drop': role}
                tree = dict(kind='drop', token=token, role=role)
            elif p.token.text == 'exchange' and p.tokens[p.pos+1].text == '(':
                p.take('exchange')
                p.take('('); role = p.name().text; p.take(','); index = raw_word(p)
                if p.token.text != ',': fail('S_BODY_WORD', 'exchange index must be a literal', p.token)
                p.take(','); word = p.name().text; p.take(')')
                if not p.accept('else') or not p.accept('{') or not p.accept('}'):
                    fail('S_BODY_POLICY', 'exchange requires an explicit empty refusal block: else {}', token)
                action = dict(exchange=role, index=index, word=word, refusal='continue')
                tree = dict(kind='exchange', token=token, role=role, index=index, word=word)
            else:
                if token.text in RESERVED or token.text == '<eof>':
                    fail('S_BODY_SCOPE', 'only raw-word locals, exchange, drop and return are in this probe', token)
                local = p.reference() if allow_nested else p.name()
                if allow_nested and p.token.text == '(':
                    has_nested = True; p.take('('); bindings = {}
                    if p.token.text != ')':
                        while True:
                            formal = p.name(); p.take(':'); actual = p.name()
                            if formal.text in bindings:
                                fail('S_DUPLICATE', 'duplicate explicit role binding', formal)
                            bindings[formal.text] = actual.text
                            if not p.accept(','): break
                    p.take(')'); policy = p.take() if p.token.text == 'both' else None
                    _, good = parse_actions(path+(len(actions),'ok'), depth+1)
                    if policy:
                        if p.token.text == 'else':
                            fail('S_BODY_POLICY', 'both already supplies each ordinary continuation', p.token)
                        bad = good
                    else:
                        if not p.accept('else'):
                            fail('S_BODY_POLICY', 'nested calls require both continuations or explicit both', local)
                        _, bad = parse_actions(path+(len(actions),'err'), depth+1)
                    tree = dict(kind='call', token=local, bindings=bindings, ok=good, err=bad, policy=policy)
                    action = {'nested_call': local.text}
                else:
                    if '.' in local.text:
                        fail('S_BODY_SCOPE', 'a local binding needs a plain name', local)
                    if local.text in locals_: fail('S_DUPLICATE', 'duplicate body-local binding', local)
                    if not p.accept(':='):
                        fail('S_BODY_SCOPE', 'body locals have inferred raw-word types; use := with a literal', local)
                    value = raw_word(p)
                    if p.token.text != ';': fail('S_BODY_WORD', 'raw-word initializers cannot contain expressions', p.token)
                    p.take(';'); locals_.add(local.text); action = {'set': local.text, 'value': value}
                    tree = dict(kind='set', token=local, name=local.text, value=value)
            positions[path+(len(actions),)] = token
            actions.append(action)
            if allow_nested: trees.append(tree)
        end = p.take('}')
        if allow_nested:
            blocks.append((trees, end))
        return actions, tuple(trees)

    def parse_arm(edge, arm):
        if edge in arms: fail('S_DUPLICATE', 'duplicate ordinary exit body', arm)
        arms[edge], tree_arms[edge] = parse_actions((edge,))
        arm_tokens[edge] = arm

    if syntax == 'explicit':
        p.take('{')
        while p.token.text != '}':
            arm = p.token
            if arm.text not in ('ok', 'err'):
                fail('S_BODY_SCOPE', 'select an ordinary ok or err body', arm)
            p.take(); parse_arm(arm.text, arm)
        p.take('}'); p.take(';')
    else:
        if p.token.text == '{': parse_arm('ok', name)
        if p.token.text == 'else':
            arm = p.take(); parse_arm('err', arm)

    if not arms:
        fail('S_BODY_SCOPE', 'the probe requires at least one explicit body', p.token)
    if has_nested:
        if count > 256:
            fail('S_LIMIT', 'at most 256 authored actions are supported', p.tokens[p.pos-1])
        # Validate the syntax before querying a provider, but leave legacy flat
        # diagnostics with their original checker. Shared both bodies occur once.
        for actions, end in blocks:
            for index, action in enumerate(actions[:-1]):
                if action['kind'] in ('call', 'return'):
                    fail('S_BODY_SCOPE', 'calls and returns terminate their sequence', actions[index+1]['token'])
            if not actions or actions[-1]['kind'] not in ('call', 'return'):
                fail('S_BODY_SCOPE', 'each body needs a terminal call or return', end)
    return ParsedBranches(arms, positions, arm_tokens, syntax, p.tokens[p.pos-1], has_nested,
                          tree_arms if allow_nested else None,
                          frozenset(t.text for t in p.tokens[start:p.pos]) if allow_nested else frozenset())


def elaborate(module, name, target, literals, parsed, library):
    """Apply fresh checked metadata without reparsing or mutating the syntax."""
    if parsed.has_nested:
        fail('S_BODY_SCOPE', 'nested syntax requires the separate checked tree profile', name)
    parts = target.text.split('.')
    if library is None or len(parts) != 2 or parts[0] != 'core':
        fail('S_BODY_SCOPE', 'select a public operation in the checked Core provider', target)
    if name.text == 'core' or 'surface_'+name.text in {'surface_export', *library.names}:
        fail('S_BODY_SCOPE', 'private body name collides with the provider or a reserved entry', name)
    try:
        operation = project(library, parts[1])
        if set(literals) != {f.name for f in operation.formals if f.core_type == 'word'}:
            raise ValueError('bind every word role and no resource role')
        if any(type(value) is not int or not 0 <= value <= MAX_DOMAIN for value in literals.values()):
            raise ValueError('authored literal bindings must stay within the Surface numeric bound')
        selected = specialize(operation, literals)
    except ValueError as error:
        fail('S_BODY_SCOPE', str(error), target)
    reserved = {f.name for f in operation.formals}
    for edge, actions in parsed.arms.items():
        for index, action in enumerate(actions):
            if 'set' in action and action['set'] in reserved:
                fail('S_BODY_SCOPE', 'a local cannot shadow provider role '+action['set'], parsed.positions[(edge, index)])
    arms = dict(parsed.arms)
    identity = tuple(edge for edge in ('ok', 'err') if edge not in arms)
    for edge in identity:
        arms[edge] = [{'return': [n for n in selected.boundary.roles(edge) if n != selected.boundary.root]}]
    try:
        plan = derive(selected, arms)
    except BranchPlanError as error:
        token = parsed.positions.get((error.edge, error.action_index), parsed.arm_tokens.get(error.edge, name))
        fail('S_BODY_PLAN', str(error), token)
    frame = {f.name for f in selected.operation.formals} | {slot.name for slot in plan.slots}
    if len(frame) > 256:
        fail('S_LIMIT', 'operation body exceeds 256 total Core frame slots, including hidden operands', name)
    return BodyProbe(module, name, library, plan, parsed.positions, identity, parsed.syntax)


def probe(source, library, *, source_name=None, syntax='explicit'):
    """Standalone experimental source wrapper; the public loader remains closed."""
    p = Parser(source, allow_imports=True, source_name=source_name)
    p.take('module'); module = p.reference().text; p.take(';')
    if p.token.text in ('pub', 'import', 'domain', 'resource', 'sum'):
        fail('S_BODY_SCOPE', 'the probe accepts one private operation declaration without imports or local types', p.token)
    name = p.name(); p.take('='); target = p.reference()
    p.take('('); literals = {}
    if p.token.text != ')':
        while True:
            formal = p.name(); p.take(':')
            if formal.text in literals:
                fail('S_DUPLICATE', 'duplicate literal-bound role', formal)
            literals[formal.text] = raw_word(p)
            if p.token.text not in (',', ')'):
                fail('S_BODY_WORD', 'provider bindings are literals, not scalar expressions', p.token)
            if not p.accept(','): break
    p.take(')')
    parsed = parse_branches(p, name, syntax=syntax)
    if p.token.text != '<eof>':
        fail('S_BODY_SCOPE', 'the probe requires one declaration', p.token)
    return elaborate(module, name, target, literals, parsed, library)
