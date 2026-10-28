"""Parsed operation continuations and standalone experimental body probes."""
from dataclasses import dataclass

from .frontend import MAX_DOMAIN, Parser, RESERVED, Diagnostic, fail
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
        prefix = 'import storage\nimport '+self.library.import_path+'\n\n'
        mappings = []
        for line, origin in origins.items():
            token = self.positions.get(origin, self.name)
            mappings.append(dict(core_line=line+3, line=token.line, column=token.column,
                **({'source': token.source} if token.source else {})))
        return prefix+body, sorted(mappings, key=lambda row: row['core_line'])


@dataclass
class ParsedBranches:
    arms: dict
    positions: dict
    arm_tokens: dict
    syntax: str
    end: object


def raw_word(p):
    token = p.token
    try:
        value = p.integer()
    except Diagnostic:
        fail('S_BODY_WORD', 'use an unsigned literal within 0..4294967295', token)
    if not 0 <= value <= MAX_DOMAIN:
        fail('S_BODY_WORD', 'authored Core-word literals retain the Surface bound 0..4294967295', token)
    return value


def parse_branches(p, name, *, syntax='continuation'):
    """Parse one declaration's bodies without querying or needing a provider."""
    if syntax not in ('explicit', 'continuation'):
        raise ValueError('unknown operation-body source probe')
    arms, positions, arm_tokens = {}, {}, {}

    def parse_arm(edge, arm):
        if edge in arms: fail('S_DUPLICATE', 'duplicate ordinary exit body', arm)
        p.take('{'); actions, locals_ = [], set()
        while p.token.text != '}':
            token = p.token
            if p.accept('return'):
                p.take('('); names = []
                if p.token.text != ')':
                    while True:
                        names.append(p.name().text)
                        if p.token.text not in (',', ')'):
                            fail('S_BODY_SCOPE', 'return role names, not expressions or stored products', p.token)
                        if not p.accept(','): break
                p.take(')'); p.take(';'); action = {'return': names}
            elif p.token.text == 'drop' and p.tokens[p.pos+1].text == '(':
                p.take('drop')
                p.take('('); role = p.name().text; p.take(')'); p.take(';')
                action = {'drop': role}
            elif p.token.text == 'exchange' and p.tokens[p.pos+1].text == '(':
                p.take('exchange')
                p.take('('); role = p.name().text; p.take(','); index = raw_word(p)
                if p.token.text != ',': fail('S_BODY_WORD', 'exchange index must be a literal', p.token)
                p.take(','); word = p.name().text; p.take(')')
                if not p.accept('else') or not p.accept('{') or not p.accept('}'):
                    fail('S_BODY_POLICY', 'exchange requires an explicit empty refusal block: else {}', token)
                action = dict(exchange=role, index=index, word=word, refusal='continue')
            else:
                if token.text in RESERVED or token.text == '<eof>':
                    fail('S_BODY_SCOPE', 'only raw-word locals, exchange, drop and return are in this probe', token)
                local = p.name()
                if local.text in locals_: fail('S_DUPLICATE', 'duplicate body-local binding', local)
                if not p.accept(':='):
                    fail('S_BODY_SCOPE', 'body locals have inferred raw-word types; use := with a literal', local)
                value = raw_word(p)
                if p.token.text != ';': fail('S_BODY_WORD', 'raw-word initializers cannot contain expressions', p.token)
                p.take(';'); locals_.add(local.text); action = {'set': local.text, 'value': value}
            positions[(edge, len(actions))] = token
            actions.append(action)
        p.take('}'); arms[edge] = actions; arm_tokens[edge] = arm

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
    return ParsedBranches(arms, positions, arm_tokens, syntax, p.tokens[p.pos-1])


def elaborate(module, name, target, literals, parsed, library):
    """Apply fresh checked metadata without reparsing or mutating the syntax."""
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
