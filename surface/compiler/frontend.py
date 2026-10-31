"""Parse, check and lower the scalar development profile to ordinary Core source.

No compiler code is used by the behavioral test oracles. This module emits Core,
never C, and does not bypass Core's public admission checks.
"""
from dataclasses import dataclass, field, replace
import hashlib
import json
import re

MAX_DOMAIN = 2**32 - 1
MAX_WORD = 2**64 - 1
PROFILE = 'scalar-0'
EXPORT_ENTRY = 'surface_export'


def is_byte_type(checked, kind):
    return kind == 'Bytes' and getattr(getattr(checked, 'library', None), 'experimental_byte_views', False)


@dataclass
class Token:
    text: str
    line: int
    column: int
    source: str | None = None


class Diagnostic(Exception):
    def __init__(self, code, message, token):
        self.code, self.message, self.token = code, message, token
        super().__init__(f'{token.line}:{token.column}: {code}: {message}')

    def record(self):
        result = dict(code=self.code, message=self.message,
                      line=self.token.line, column=self.token.column)
        if self.token.source is not None:
            result['source'] = self.token.source
        return result


def fail(code, message, token):
    raise Diagnostic(code, message, token)


def lex(source):
    if len(source.encode()) > 65536:
        fail('S_LIMIT', 'source exceeds the 64 KiB development budget', Token('', 1, 1))
    pattern = re.compile(r'\s+|//[^\n]*|/\*[\s\S]*?\*/|0x[0-9a-fA-F](?:_?[0-9a-fA-F])*|[0-9](?:_?[0-9])*|[A-Za-z_][A-Za-z_0-9]*|:=|->|=>|\.\.|==|!=|<=|>=|&&|\|\||[{}();,:.+*<>=!?/%\[\]-]')
    tokens, offset, line, column = [], 0, 1, 1
    while offset < len(source):
        match = pattern.match(source, offset)
        if not match:
            fail('S_SYNTAX', 'unexpected character or unsupported literal', Token(source[offset], line, column))
        text = match[0]
        if not text.isspace() and not text.startswith(('//', '/*')):
            tokens.append(Token(text, line, column))
        if '\n' in text:
            line += text.count('\n')
            column = len(text.rsplit('\n', 1)[1]) + 1
        else:
            column += len(text)
        offset = match.end()
        if len(tokens) > 8192:
            fail('S_LIMIT', 'token budget exceeded', tokens[-1])
    tokens.append(Token('<eof>', line, column))
    return tokens


class Type:
    def __init__(self, name=None):
        self.parent = self
        self.name = name

    def root(self):
        root = self
        while root.parent is not root:
            root = root.parent
        current = self
        while current.parent is not current:
            parent = current.parent
            current.parent = root
            current = parent
        return root


def unify(a, b, token):
    a, b = a.root(), b.root()
    if a is b:
        return
    if a.name and b.name and a.name != b.name:
        fail('S_TYPE', f'incompatible contracts {a.name} and {b.name}; use an explicit conversion', token)
    a.parent = b
    b.name = b.name or a.name


@dataclass
class Node:
    kind: str
    token: Token
    value: object = None
    children: list = field(default_factory=list)
    type: Type = field(default_factory=Type)
    binding: object = None
    constant: object = None
    constructor: str | None = None

    @property
    def constructor_name(self):
        # Module resolution preserves a bare contextual tag independently from
        # its lexical function/domain target. Qualified calls have no such tag.
        return self.constructor if self.constructor is not None else self.value


@dataclass(eq=False)
class Binding:
    name: str
    token: Token
    type: Type


class OutcomeType:
    @property
    def width(self):
        return 1 + max(len(types) for _, types in self.variants())

    def payloads(self, tag):
        return dict(self.variants()).get(tag)


@dataclass(frozen=True)
class ResultType(OutcomeType):
    ok: str
    err: str

    def api(self):
        return {'Result': [self.ok, self.err]}

    def __str__(self):
        return f'Result[{self.ok},{self.err}]'

    def variants(self):
        return (('Ok', (self.ok,)), ('Err', (self.err,)))


@dataclass(frozen=True)
class SumType(OutcomeType):
    name: str
    alternatives: tuple

    def variants(self):
        return self.alternatives

    def api(self):
        return self.name

    def __str__(self):
        return self.name


@dataclass
class Forwarding:
    target: Token
    bindings: list
    start: Token
    end: Token
    branches: object | None = None


@dataclass
class CoreTarget:
    token: Token
    arguments: tuple


@dataclass
class Function:
    name: str
    token: Token
    public: bool
    params: list
    result: str | OutcomeType | None
    body: list | None
    bindings: list = field(default_factory=list)
    parameter_types: list = field(default_factory=list)
    modes: dict = field(default_factory=dict)
    annotations: dict = field(default_factory=dict)
    forwarding: Forwarding | None = None
    core_target: CoreTarget | None = None
    module_only: bool = False
    lexical: object | None = None
    body_span: tuple[Token, Token] | None = None


RESERVED = set('module import pub domain type record sum resource interface impl const view edit take using return if else while for parallel in match scope break continue unsafe spawn await true false'.split())
PRECEDENCE = {'||': 1, '&&': 2, '==': 3, '!=': 3, '<': 4, '<=': 4,
              '>': 4, '>=': 4, '+': 5, '-': 5, '*': 6, '/': 6, '%': 6}


class Parser:
    def __init__(self, source, *, allow_imports=False, source_name=None, experimental_nested=False,
                 experimental_lexical=False, experimental_byte_views=False):
        try:
            self.tokens = lex(source)
        except Diagnostic as error:
            error.token.source = source_name
            raise
        for token in self.tokens:
            token.source = source_name
        self.pos, self.depth = 0, 0
        self.allow_imports = allow_imports
        self.experimental_nested = experimental_nested
        self.experimental_lexical = experimental_lexical
        self.experimental_byte_views = experimental_byte_views
        self.imports, self.public, self.declaration_tokens = [], set(), {}
        self.sums = {}
        self.sum_tokens = {}
        self.resources = {}

    @property
    def token(self):
        return self.tokens[self.pos]

    def take(self, text=None):
        token = self.token
        if text is not None and token.text != text:
            fail('S_SYNTAX', f'expected {text}, found {token.text}', token)
        self.pos += 1
        return token

    def accept(self, text):
        if self.token.text == text:
            self.take()
            return True
        return False

    def name(self):
        token = self.token
        if not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', token.text) or token.text in RESERVED:
            fail('S_SYNTAX', 'expected an identifier', token)
        return self.take()

    def integer(self):
        token = self.take()
        if not re.fullmatch(r'0x[0-9a-fA-F](?:_?[0-9a-fA-F])*|[0-9](?:_?[0-9])*', token.text):
            fail('S_SYNTAX', 'expected integer literal', token)
        if len(token.text) > 64:
            fail('S_LIMIT', 'integer literal exceeds the development parsing budget', token)
        return int(token.text.replace('_', ''), 16 if token.text.startswith('0x') else 10)

    def reference(self):
        token = self.name()
        if not self.allow_imports or self.token.text != '.':
            return token
        text = token.text
        while self.accept('.'):
            text += '.' + self.name().text
        return Token(text, token.line, token.column, token.source)

    def type_name(self):
        kind = self.reference().text
        if not self.accept('['):
            return kind
        if kind != 'Result':
            fail('S_UNSUPPORTED', 'only scalar Result contracts are supported', self.token)
        ok = self.reference().text
        if self.token.text == '[':
            fail('S_UNSUPPORTED', 'nested Result payloads are not supported', self.token)
        self.take(','); err = self.reference().text
        if self.token.text == '[':
            fail('S_UNSUPPORTED', 'nested Result payloads are not supported', self.token)
        self.take(']')
        return ResultType(ok, err)

    def parse(self):
        self.take('module')
        module = self.name().text
        while self.accept('.'):
            module += '.' + self.name().text
        self.take(';')
        if self.allow_imports:
            while self.accept('import'):
                path = self.reference()
                alias = self.name() if self.accept('as') else Token(
                    path.text.rsplit('.', 1)[-1], path.line, path.column, path.source)
                self.take(';')
                self.imports.append((path, alias))
        domains, functions, declared = {}, {}, {'Bool'}
        while self.token.text != '<eof>':
            if self.allow_imports and self.token.text == 'import':
                fail('S_IMPORT', 'imports must precede declarations', self.token)
            start = self.token
            public = self.accept('pub')
            if self.accept('domain'):
                name = self.name(); self.take('=')
                low = (-1 if self.accept('-') else 1) * self.integer()
                self.take('..')
                high = (-1 if self.accept('-') else 1) * self.integer()
                self.take(';')
                if low > high:
                    fail('S_DOMAIN', 'domain lower bound exceeds upper bound', name)
                if low < 0 or high > MAX_DOMAIN:
                    fail('S_UNSUPPORTED', 'scalar-0 admits domains within 0..4294967295', name)
                obj = (low, high)
                target = domains
            elif self.accept('resource'):
                name = self.name()
                finalizer = self.name() if self.accept('using') else None
                self.take(';')
                obj = finalizer; target = self.resources
            elif self.accept('sum'):
                name = self.name()
                self.sum_tokens[name.text] = name
                if self.token.text == '[':
                    fail('S_UNSUPPORTED', 'generic sums are outside scalar-0', self.token)
                self.take('{'); variants = []
                while self.token.text != '}':
                    tag = self.name(); payloads = []
                    if tag.text == '_':
                        fail('S_SYNTAX', 'underscore is reserved for discarded pattern payloads', tag)
                    if any(v == tag.text for v, _ in variants):
                        fail('S_DUPLICATE', 'duplicate outcome alternative', tag)
                    if self.accept('('):
                        payloads.append(self.type_name())
                        while self.accept(','):
                            payloads.append(self.type_name())
                        self.take(')')
                    if len(payloads) > 3:
                        fail('S_UNSUPPORTED', 'scalar-0 admits at most three payloads per named alternative', tag)
                    variants.append((tag.text, tuple(payloads)))
                    if not self.accept(','):
                        break
                self.take('}')
                if not variants:
                    fail('S_UNSUPPORTED', 'empty sums are outside scalar-0', name)
                obj = SumType(name.text, tuple(variants)); target = self.sums
            else:
                if self.token.text in RESERVED:
                    fail('S_UNSUPPORTED', 'declaration is outside scalar-0', self.token)
                name = self.name()
                if self.token.text == '[':
                    fail('S_UNSUPPORTED', 'generic declarations are outside scalar-0', self.token)
                if self.accept('='):
                    obj = self.forwarding(start, name, public)
                elif self.allow_imports and self.lexical_header():
                    from .operation_lexical_source import parse_declaration
                    declaration = parse_declaration(self, module, name, start=start)
                    obj = Function(name.text, name, public, [], None, None, lexical=declaration)
                else:
                    self.take('(')
                    params, modes, annotations = [], {}, {}
                    if self.token.text != ')':
                        while True:
                            mode = self.take().text if self.token.text in ('view', 'edit', 'take') else None
                            param = self.name()
                            if mode: modes[param.text] = mode
                            kind = None
                            if self.accept(':'):
                                kind = self.token
                                annotations[param.text] = self.type_name()
                            if public and kind is None:
                                fail('S_SIGNATURE', 'public parameters require explicit contracts', param)
                            params.append((param, kind))
                            if not self.accept(','):
                                break
                    self.take(')')
                    if self.token.text != '->':
                        fail('S_UNSUPPORTED', 'an explicit return contract is required', self.token)
                    self.take('->'); result = self.type_name()
                    core_target = None
                    body_span = None
                    if self.accept('='):
                        target = self.name(); arguments = []
                        if self.accept('['):
                            arguments.append(self.name().text)
                            while self.accept(','):
                                arguments.append(self.name().text)
                            self.take(']')
                        self.take(';')
                        core_target = CoreTarget(target, tuple(arguments))
                        body = None
                    else:
                        if self.accept(';'):
                            body = None
                        else:
                            opening = self.token
                            body = self.block()
                            body_span = (opening, self.tokens[self.pos-1])
                    obj = Function(name.text, name, public, params, result, body)
                    obj.modes = modes
                    obj.annotations = annotations
                    obj.core_target = core_target
                    obj.body_span = body_span
                target = functions
            if name.text in declared:
                fail('S_DUPLICATE', f'duplicate declaration {name.text}', name)
            declared.add(name.text); target[name.text] = obj
            self.declaration_tokens[name.text] = name
            if public:
                self.public.add(name.text)
        if not functions and not self.allow_imports:
            fail('S_ENTRY', 'module has no function', self.token)
        return module, domains, functions

    def lexical_header(self):
        """Only a balanced outer header followed by '=' selects this grammar."""
        if self.token.text != '(': return False
        depth = 0
        for index in range(self.pos, len(self.tokens) - 1):
            depth += (self.tokens[index].text == '(') - (self.tokens[index].text == ')')
            if depth == 0: return self.tokens[index + 1].text == '='
        return False

    def forwarding(self, start, name, public):
        if not self.allow_imports:
            fail('S_FORWARD', 'forwarding declarations require the module loader', name)
        target = self.reference()
        if '.' not in target.text:
            fail('S_FORWARD', 'forwarding requires a direct imported public function', target)
        # A local parenthesis scan selects the literal grammar before parsing
        # bindings. Ordinary forwarding keeps its existing scalar diagnostics;
        # operation bodies keep the probe's stricter raw-word grammar.
        depth, has_body = 0, False
        for index in range(self.pos, len(self.tokens)-1):
            depth += (self.tokens[index].text == '(') - (self.tokens[index].text == ')')
            if depth == 0:
                has_body = self.tokens[index+1].text in ('{', 'else')
                break
        self.take('('); bindings, names = [], set()
        if self.token.text != ')':
            while True:
                formal = self.name(); self.take(':')
                if formal.text in names:
                    fail('S_DUPLICATE', 'duplicate forwarding binding', formal)
                names.add(formal.text)
                if has_body:
                    from .operation_bodies import raw_word
                    token = self.token
                    value = Node('int', token, value=raw_word(self))
                    if self.token.text not in (',', ')'):
                        fail('S_BODY_WORD', 'provider bindings are literals, not scalar expressions', self.token)
                else:
                    if self.token.text == '-':
                        fail('S_FORWARD', 'forwarding bindings require unsigned scalar literals', self.token)
                    value = self.expression()
                    if value.kind not in ('int', 'bool'):
                        fail('S_FORWARD', 'forwarding bindings require scalar literals', value.token)
                bindings.append((formal, value))
                if not self.accept(','):
                    break
        self.take(')'); branches = None
        if has_body:
            from .operation_bodies import parse_branches
            branches = parse_branches(self, name, allow_nested=True)
            end = branches.end
        else:
            end = self.take(';')
        return Function(name.text, name, public, [], None, None,
                        forwarding=Forwarding(target, bindings, start, end, branches))

    def block(self):
        self.depth += 1
        if self.depth > 32:
            fail('S_LIMIT', 'block nesting budget exceeded', self.token)
        self.take('{'); statements = []
        while self.token.text != '}':
            if self.token.text == '<eof>':
                fail('S_SYNTAX', 'unterminated block', self.token)
            statements.append(self.statement())
        self.take('}'); self.depth -= 1
        return statements

    def statement(self):
        token = self.token
        if self.accept('return'):
            value = self.expression(); self.take(';')
            return Node('return', token, children=[value])
        if self.accept('match'):
            value = self.expression(); self.take('{'); arms = []
            while self.token.text != '}':
                tag = self.name()
                payloads = []
                if self.accept('('):
                    payloads.append(self.name())
                    while self.accept(','):
                        payloads.append(self.name())
                    self.take(')')
                self.take('=>')
                arms.append(Node('arm', tag, value=payloads, children=self.block()))
            self.take('}')
            return Node('match', token, value=arms, children=[value])
        if self.accept('if'):
            condition = self.expression(); yes = self.block(); no = []
            if self.accept('else'):
                if self.token.text == 'if':
                    self.depth += 1
                    if self.depth > 32:
                        fail('S_LIMIT', 'conditional nesting budget exceeded', self.token)
                    no = [self.statement()]
                    self.depth -= 1
                else:
                    no = self.block()
            return Node('if', token, children=[condition, yes, no])
        if self.accept('while'):
            condition = self.expression()
            return Node('while', token, children=[condition, self.block()])
        if token.text in ('break', 'continue'):
            self.take(); self.take(';'); return Node(token.text, token)
        if token.text in RESERVED or token.text == '{':
            fail('S_UNSUPPORTED', 'statement is outside scalar-0', token)
        name = self.name(); annotation = None
        if self.accept(':'):
            annotation = self.type_name()
        if self.accept(':='):
            kind = 'bind'
        else:
            if annotation:
                fail('S_SYNTAX', 'type annotation requires a binding', name)
            self.take('='); kind = 'assign'
        value = self.expression(); self.take(';')
        return Node(kind, name, value=annotation, children=[value])

    def expression(self, minimum=0, depth=0):
        if depth > 48:
            fail('S_LIMIT', 'expression nesting budget exceeded', self.token)
        token = self.token
        if self.accept('!'):
            left = Node('not', token, children=[self.expression(7, depth + 1)])
        elif token.text == '-':
            fail('S_UNSUPPORTED', 'signed unary operations are outside scalar-0', token)
        elif self.accept('('):
            left = self.expression(0, depth + 1); self.take(')')
        elif token.text in ('true', 'false'):
            self.take(); left = Node('bool', token, value=token.text == 'true')
        elif token.text[0:1].isdigit():
            left = Node('int', token, value=self.integer())
        else:
            name = self.reference()
            if self.accept('('):
                args = []
                if self.token.text != ')':
                    while True:
                        args.append(self.expression(0, depth + 1))
                        if not self.accept(','):
                            break
                self.take(')'); left = Node('call', name, value=name.text, children=args)
            else:
                left = Node('name', name, value=name.text)
        if self.experimental_byte_views and self.accept('['):
            first=self.expression(0,depth+1);self.take('..')
            last=self.expression(0,depth+1);self.take(']')
            left=Node('byte_window',left.token,children=[left,first,last])
        while self.token.text == '?':
            left = Node('propagate', self.take(), children=[left])
        comparisons = set()
        while PRECEDENCE.get(self.token.text, -1) >= minimum:
            op = self.take()
            precedence = PRECEDENCE[op.text]
            if precedence in (3, 4):
                if precedence in comparisons:
                    fail('S_SYNTAX', 'comparison operators require explicit grouping', op)
                comparisons.add(precedence)
            right = self.expression(PRECEDENCE[op.text] + 1, depth + 1)
            left = Node('binary', op, value=op.text, children=[left, right])
        return left


def export_target(checked, requested):
    if requested is None:
        return EXPORT_ENTRY
    if not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', requested):
        raise ValueError('--export-name requires one ASCII identifier')
    if checked.library and requested in checked.library.names:
        raise ValueError('--export-name collides with a public Core provider procedure')
    return requested


class Checked:
    def prepare_core_instances(self):
        from .core_instances import select
        # ModuleLibrary wraps the same checked provider with lexical names.
        provider = getattr(self.library, 'library', self.library)
        for fn in self.functions.values():
            if fn.core_target is None:
                continue
            target = fn.core_target
            if provider is None or fn.public or fn.body is not None:
                fail('S_LIBRARY', 'explicit Core targets require a private prototype and checked provider', target.token)
            try:
                self.core_instances[fn.name] = select(provider, target.token.text, target.arguments)
            except ValueError as error:
                fail('S_LIBRARY', str(error), target.token)
        # A finalizer determines physical representation, never logical identity.
        # Do this before binding operations so declaration order is irrelevant.
        for nominal, finalizer in self.resources.items():
            if finalizer is None:
                continue
            instance = self.core_instances.get(finalizer.text)
            if instance is None:
                continue
            try:
                ty, spelling = instance.terminal_type()
            except ValueError as error:
                fail('S_LIBRARY', str(error), finalizer)
            self.resource_core_types[nominal] = ty
            self.resource_core_names[nominal] = spelling

    def __init__(self, source, library=None, *, parsed=None):
        self._prepare(source, library, parsed=parsed)
        self._validate_ownership()

    def _prepare(self, source, library=None, *, parsed=None):
        """Private typed phase; only a fully validated Checked may be emitted."""
        self._ownership_validated = False
        self.source = source
        self.library, self.externals = library, {}
        parser = parsed if parsed is not None else Parser(source,
            experimental_byte_views=getattr(library,'experimental_byte_views',False))
        self.module, self.domains, self.functions = parser.parse()
        self.sums = parser.sums
        self.resources = parser.resources
        self.api_resource_names = set()
        self.core_instances, self.resource_core_types = {}, {}
        self.resource_core_names = dict(getattr(library, 'resources', {}))
        from .byte_calls import prepare as prepare_bytes
        prepare_bytes(self,parser)
        from .operation_units import prepare
        prepare(self, parser)
        self.prepare_core_instances()
        self.nodes, self.stored, self.calls, self.conversions = [], [], {}, []
        self.constructor_names = {'Ok', 'Err'}
        for kind in self.sums.values():
            if self.owns(kind):
                # The owner binder transports one scalar beside the owner.
                # Wider copyable sums must not silently widen that contract.
                if any(len(fields) > 2 for _, fields in kind.variants()):
                    fail('S_UNSUPPORTED', 'owner outcomes admit at most one scalar beside the owner', parser.sum_tokens[kind.name])
                owners = [[p for p in fields if p in self.resources] for _, fields in kind.variants()]
                if ({tag for tag, _ in kind.variants()} != {'Ok', 'Err'} or
                        any(len(group) != 1 for group in owners)):
                    fail('S_RESOURCE', 'owner outcomes require one owner type on each of Ok and Err', parser.sum_tokens[kind.name])
            for tag, payloads in kind.variants():
                self.constructor_names.add(tag)
                for payload in payloads:
                    if payload not in self.resources:
                        self.scalar_type(payload, parser.sum_tokens[kind.name])
        for fn in self.functions.values():
            owner_result = isinstance(fn.result, ResultType) and fn.result.ok in self.resources
            owner_sum = self.sums.get(fn.result) if isinstance(fn.result, str) else None
            transition = owner_sum is not None and self.owns(owner_sum)
            if owner_result:
                if fn.body is not None or fn.public:
                    fail('S_RESOURCE', 'owner results require a private acquisition prototype', fn.token)
                self.scalar_type(fn.result.err, fn.token)
            elif transition:
                if fn.body is not None or fn.public:
                    fail('S_RESOURCE', 'owner outcomes require a private Core transition prototype', fn.token)
                fn.result = owner_sum
            else:
                fn.result = self.named_type(fn.result, fn.token).name
            if isinstance(fn.result, OutcomeType) and fn.result.payloads(fn.name) is not None:
                fail('S_DUPLICATE', f'{fn.name} also names an alternative of {fn.result}; rename the helper', fn.token)
            owners = []
            for param, kind in fn.params:
                mode = fn.modes.get(param.text)
                annotation = fn.annotations.get(param.text)
                if annotation == 'Bytes' and getattr(library,'experimental_byte_views',False):
                    if mode != 'view':
                        fail('S_VIEW','byte roots require explicit view access',param)
                    fn.parameter_types.append(Type('Bytes'))
                elif isinstance(annotation, OutcomeType) or annotation in self.sums:
                    if fn.body is None or mode:
                        fail('S_UNSUPPORTED', 'copyable outcome inputs require a Surface body and value access', param)
                    fn.parameter_types.append(self.named_type(annotation, kind))
                elif kind and kind.text in self.resources:
                    if kind.text in self.operation_roots:
                        if fn.public or mode != 'view':
                            fail('S_OPERATION', 'an exact view requires private explicit view access', param)
                    elif kind.text in self.pending_resources:
                        if fn.public or mode != 'take':
                            fail('S_OPERATION', 'a pending duty requires private explicit take access', param)
                    elif fn.public or mode not in ('edit', 'take') or (fn.body is not None and mode != 'edit'):
                        fail('S_RESOURCE', 'private owner inputs require edit/take; Surface bodies support edit only', param)
                    owners.append((param.text, kind.text, mode))
                    fn.parameter_types.append(Type(kind.text))
                else:
                    if mode:
                        fail('S_RESOURCE', 'access modes require an opaque owner input', param)
                    fn.parameter_types.append(self.scalar_type(kind.text, kind) if kind else Type())
            if fn.body is not None:
                from .operation_units import signature
                if not signature(self, fn, owners) and len(owners) > 1:
                    fail('S_RESOURCE', 'a Surface helper supports at most one retained owner', fn.token)
            if fn.body is None:
                if fn.name in self.operation_sinks:
                    self.externals[fn.name] = self.operation_sinks[fn.name]
                    continue
                if any(kind is None for _, kind in fn.params):
                    fail('S_SIGNATURE', 'Core prototypes require explicit parameter domains', fn.token)
                structured = (getattr(library, 'experimental_word_outcomes', False) and
                              isinstance(fn.result, SumType) and not transition)
                if library is None or fn.public or not (isinstance(fn.result, ResultType) or transition or structured):
                    fail('S_LIBRARY', 'Core prototypes require --core-library, private visibility and a scalar Result', fn.token)
                try:
                    parameters = [token.text for token, _ in fn.params]
                    instance = self.core_instances.get(fn.name)
                    if structured:
                        if (owners or instance or set(dict(fn.result.variants())) != {'Ok', 'Err'} or
                                any(isinstance(kind.root().name, OutcomeType) for kind in fn.parameter_types)):
                            fail('S_LIBRARY', 'structured word calls require scalar inputs and exactly Ok/Err alternatives', fn.token)
                        byte_inputs=[token.text for (token,_),kind in zip(fn.params,fn.parameter_types)
                                     if is_byte_type(self,kind.root().name)]
                        counts=(len(fn.result.payloads('Ok')),len(fn.result.payloads('Err')))
                        self.externals[fn.name] = (library.bind_byte_outcome(fn.name,parameters,byte_inputs[0],*counts)
                            if byte_inputs else library.bind_outcome(fn.name,parameters,*counts))
                        continue
                    if transition:
                        if instance:
                            fail('S_LIBRARY', 'explicit Core transition instances require a separate profile', fn.token)
                        if len(owners) != 1:
                            fail('S_RESOURCE', 'a transition requires exactly one input owner', fn.token)
                        scalar_kinds = tuple(next((p for p in fn.result.payloads(tag) if p not in self.resources), None)
                                             for tag in ('Ok', 'Err'))
                        singletons = tuple(0 if kind is None else self.domains[kind][0]
                            if kind in self.domains and self.domains[kind][0] == self.domains[kind][1] else None
                            for kind in scalar_kinds)
                        owner, nominal, mode = owners[0]
                        output = next(p for p in fn.result.payloads('Ok') if p in self.resources)
                        error_output = next(p for p in fn.result.payloads('Err') if p in self.resources)
                        if any(kind in self.resource_core_types for kind in (nominal, output, error_output)):
                            fail('S_LIBRARY', 'explicit instance resources cannot use implicit transitions', fn.token)
                        self.externals[fn.name] = library.bind_transition(fn.name, parameters, nominal, mode,
                            owner, output, scalar_kinds, singletons, error_output)
                        continue
                    ranges = [self.domains.get(kind, (0, 1)) for kind in (fn.result.ok, fn.result.err)]
                    singletons = tuple(low if low == high else None for low, high in ranges)
                    if owner_result or owners:
                        if len(owners) > 1 or (owner_result and owners):
                            fail('S_RESOURCE', 'one owner per Core call; transfers are not admitted', fn.token)
                        owner, nominal, mode = owners[0] if owners else (None, fn.result.ok, 'acquire')
                        if owner_result: singletons = (0, singletons[1])
                        if instance:
                            ty = self.resource_core_types.get(nominal)
                            if ty is None:
                                fail('S_LIBRARY', 'explicit owner instance requires an explicit resource finalizer', fn.token)
                            actual, _ = instance.owner_type()
                            if actual != ty:
                                fail('S_LIBRARY', 'instance owner type differs from the selected resource finalizer', fn.token)
                            plan = instance.library._bind_owner_type(instance.procedure['name'], parameters,
                                nominal, ty, mode, owner, singletons, require_retained_inputs=False)
                            self.externals[fn.name] = replace(plan, procedure=instance.callee)
                        else:
                            if nominal in self.resource_core_types:
                                fail('S_LIBRARY', 'explicit instance resources require explicit operation targets', fn.token)
                            self.externals[fn.name] = library.bind_owner(fn.name, parameters, nominal, mode, owner, singletons)
                    else:
                        if instance:
                            plan = instance.library.bind(instance.procedure['name'], parameters, singletons)
                            self.externals[fn.name] = replace(plan, procedure=instance.callee)
                        else:
                            self.externals[fn.name] = library.bind(fn.name, parameters, singletons)
                except ValueError as error:
                    fail('S_LIBRARY', str(error), fn.token)
        for nominal, token in self.resources.items():
            if token is None:
                continue
            plan = self.externals.get(token.text)
            if (getattr(plan, 'mode', None) != 'take' or plan.nominal != nominal or
                    plan.inputs != (plan.owner,)):
                fail('S_RESOURCE', 'trap finalizer must consume only this owner on both exits', token)
        from .inference import infer_outcome_inputs
        infer_outcome_inputs(self)
        for fn in self.functions.values():
            self.current = fn
            scope = {}
            for (token, _), kind in zip(fn.params, fn.parameter_types):
                if token.text in scope:
                    fail('S_DUPLICATE', 'duplicate parameter', token)
                binding = Binding(token.text, token, kind)
                scope[token.text] = binding; fn.bindings.append(binding)
            from .operation_units import bind_parameters
            bind_parameters(self, fn)
            self.calls[fn.name] = set()
            if fn.body is None:
                continue
            if not self.statements(fn.body, [scope], 0, reuse_scope=True):
                fail('S_RETURN', 'function can finish without returning a value', fn.token)
        # Apply conversion context only after all call/body constraints are known.
        # A cast's destination must not prematurely fix a private input's domain.
        contexts = {}
        for node in self.conversions:
            operand = node.children[0].type.root()
            if operand.name is None:
                contexts.setdefault(operand, []).append(node)
        for operand, nodes in contexts.items():
            if len({node.value for node in nodes}) != 1:
                fail('S_INFERENCE', 'ambiguous conversion operand contract; add an annotation', nodes[0].token)
            unify(operand, nodes[0].type, nodes[0].token)
        for fn in self.functions.values():
            for (token, _), kind in zip(fn.params, fn.parameter_types):
                if kind.root().name is None:
                    fail('S_INFERENCE', 'unresolved private parameter contract; add an annotation', token)
                if is_byte_type(self,kind.root().name) and (fn.annotations.get(token.text)!='Bytes' or fn.modes.get(token.text)!='view'):
                    fail('S_VIEW','byte roots require an explicit Bytes/view signature',token)
                if (kind.root().name in self.resources and
                        fn.annotations.get(token.text) != kind.root().name):
                    fail('S_RESOURCE', 'owner inputs require an explicit resource type and access mode', token)
        for node in self.nodes:
            name = node.type.root().name
            if name is None:
                fail('S_INFERENCE', 'unresolved numeric contract; add an annotation', node.token)
            if node.kind == 'int' and name == 'Bool':
                fail('S_TYPE', 'integer is not Bool', node.token)
            if node.kind == 'int' and node.value > MAX_DOMAIN:
                fail('S_UNSUPPORTED', 'operation literal exceeds the scalar-0 arithmetic budget', node.token)
            if node.kind == 'binary' and node.value in ('+', '-', '*', '<', '<=', '>', '>='):
                if node.children[0].type.root().name == 'Bool':
                    fail('S_TYPE', 'numeric operation on Bool', node.token)
        for node in reversed(self.nodes):
            self.constant_value(node)
        for node in self.stored:
            self.check_constant_range(node)
        self.call_heights = {}
        for name in self.functions:
            self.check_calls(name, [])

    def _validate_ownership(self):
        if self.resources:
            from .ownership import check_ownership
            check_ownership(self)
        self._ownership_validated = True

    def owns(self, kind):
        return isinstance(kind, OutcomeType) and any(p in self.resources for _, fields in kind.variants() for p in fields)

    def named_type(self, name, token):
        resolved = self.sums.get(name, name) if isinstance(name, str) else name
        if self.owns(resolved):
            fail('S_RESOURCE', 'owner outcomes require a direct match of a private Core transition', token)
        if isinstance(name, ResultType):
            self.scalar_type(name.ok, token); self.scalar_type(name.err, token)
            return Type(name)
        if isinstance(name, SumType):
            return Type(name)
        if name in self.sums:
            return Type(self.sums[name])
        return self.scalar_type(name, token)

    def scalar_type(self, name, token):
        if isinstance(name, str) and name in self.resources:
            fail('S_RESOURCE', 'opaque owners are not copyable scalar values', token)
        if isinstance(name, OutcomeType) or name in self.sums:
            fail('S_UNSUPPORTED', 'outcome parameters and nested payloads are outside scalar-0', token)
        if name != 'Bool' and name not in self.domains:
            fail('S_TYPE', f'unknown type {name}', token)
        return Type(name)

    def lookup(self, scopes, node):
        for scope in reversed(scopes):
            if node.token.text in scope:
                return scope[node.token.text]
        fail('S_NAME', f'unbound name {node.token.text}', node.token)

    def expression(self, node, scopes, depth=0):
        if depth > 64:
            fail('S_LIMIT', 'semantic expression depth exceeds 64', node.token)
        self.nodes.append(node)
        if node.kind == 'name':
            node.binding = self.lookup(scopes, node)
            if is_byte_type(self,node.binding.type.root().name):
                fail('S_VIEW','a byte root is available only as a view call argument',node.token)
            if node.binding.type.root().name in self.resources:
                fail('S_RESOURCE', 'owner use requires an edit/take argument', node.token)
            if isinstance(node.binding.type.root().name, OutcomeType):
                fail('S_TYPE', 'Result value requires a Result binding, return or match', node.token)
            unify(node.type, node.binding.type, node.token)
        elif node.kind == 'bool':
            unify(node.type, Type('Bool'), node.token)
        elif node.kind=='byte_window':
            fail('S_VIEW','byte windows are call-local arguments, not stored values',node.token)
        elif node.kind == 'int':
            pass
        elif node.kind == 'propagate':
            if not isinstance(self.current.result, ResultType):
                fail('S_RESULT', 'propagation requires an enclosing Result return contract', node.token)
            kind = self.result_value(node.children[0], scopes)
            if not isinstance(kind, ResultType):
                fail('S_RESULT', 'propagation requires a Result operand', node.token)
            if kind.err != self.current.result.err:
                fail('S_TYPE', 'propagated error contracts must match exactly', node.token)
            unify(node.type, Type(kind.ok), node.token)
        elif node.kind == 'not':
            self.expression(node.children[0], scopes, depth + 1)
            unify(node.children[0].type, Type('Bool'), node.token)
            unify(node.type, Type('Bool'), node.token)
        elif node.kind == 'binary':
            if node.value in ('/', '%'):
                fail('S_UNSUPPORTED', 'division/remainder are outside scalar-0', node.token)
            left, right = node.children
            self.expression(left, scopes, depth + 1); self.expression(right, scopes, depth + 1)
            unify(left.type, right.type, node.token)
            if node.value in ('&&', '||'):
                unify(left.type, Type('Bool'), node.token)
            if node.value in ('+', '-', '*'):
                unify(node.type, left.type, node.token)
            else:
                unify(node.type, Type('Bool'), node.token)
        elif node.kind == 'call':
            if node.value in self.domains:
                if len(node.children) != 1:
                    fail('S_ARITY', 'domain conversion expects one argument', node.token)
                self.expression(node.children[0], scopes, depth + 1)
                node.kind = 'convert'
                unify(node.type, Type(node.value), node.token)
                self.conversions.append(node)
            else:
                fn = self.functions.get(node.value)
                if fn is None:
                    fail('S_NAME', f'unknown function {node.value}', node.token)
                if isinstance(fn.result, OutcomeType):
                    fail('S_UNSUPPORTED', 'Result calls require a binding, assignment, return or match', node.token)
                self.call_arguments(node, fn, scopes, depth + 1)
                unify(node.type, Type(fn.result), node.token)

    def call_arguments(self, node, fn, scopes, depth=0):
        if len(node.children) != len(fn.params):
            fail('S_ARITY', f'{node.value} expects {len(fn.params)} arguments', node.token)
        for arg, kind in zip(node.children, fn.parameter_types):
            expected = kind.root().name
            if isinstance(expected, OutcomeType):
                self.result_value(arg, scopes, expected)
            elif is_byte_type(self,expected):
                from .byte_calls import argument
                argument(self,arg,fn,scopes)
            elif expected in self.resources:
                if arg.kind != 'name':
                    fail('S_RESOURCE', 'owner argument must name its original local', arg.token)
                arg.binding = self.lookup(scopes, arg); arg.type = arg.binding.type
                actual = arg.type.root().name
                if actual is not None and actual != expected:
                    fail('S_TYPE', f'{fn.name} requires {expected}; {arg.value} holds {actual}', arg.token)
            else:
                if expected is None and self.is_result_value(arg, scopes):
                    if arg.kind == 'call' and arg.constructor_name in self.constructor_names and arg.value not in self.functions:
                        fail('S_INFERENCE', 'constructor needs a determined private outcome contract; add an annotation', arg.token)
                    fail('S_TYPE', 'outcome arguments require an explicit private parameter contract', arg.token)
                self.expression(arg, scopes, depth)
            unify(arg.type, kind, arg.token); self.stored.append(arg)
        from .operation_units import check_call
        check_call(self, node, fn)
        self.calls[self.current.name].add(fn.name)

    def result_value(self, node, scopes, expected=None, allow_owner=False):
        """Check a complete Result value; scalar payloads remain copyable.

        Constructors require a closed context. No partial Result inference or
        implicit lifting of scalars is introduced by local storage.
        """
        if node.kind == 'name':
            node.binding = self.lookup(scopes, node)
            kind = node.binding.type.root().name
        elif node.kind == 'call' and expected is not None and expected.payloads(node.constructor_name) is not None:
            payloads = expected.payloads(node.constructor_name)
            if len(node.children) != len(payloads):
                fail('S_ARITY', f'{node.value} expects {len(payloads)} payloads', node.token)
            for payload, kind in zip(node.children, payloads):
                self.expression(payload, scopes)
                unify(payload.type, Type(kind), payload.token)
                self.stored.append(payload)
            node.value = node.constructor_name
            node.kind = 'result'; kind = expected
        elif node.kind == 'call':
            fn = self.functions.get(node.value)
            if fn is None:
                if node.constructor_name in self.constructor_names:
                    if expected is not None:
                        fail('S_TYPE', f'{node.value} is not an alternative of {expected}', node.token)
                    fail('S_INFERENCE', 'outcome constructor needs an explicit matching contract', node.token)
                fail('S_NAME', f'unknown function {node.value}', node.token)
            kind = fn.result
            if isinstance(kind, OutcomeType):
                if self.owns(kind) and not allow_owner:
                    fail('S_RESOURCE', 'acquisition requires a direct match with an owner binding', node.token)
                self.call_arguments(node, fn, scopes)
        else:
            kind = None
        if not isinstance(kind, OutcomeType):
            fail('S_RESULT', 'expected an outcome constructor, local or helper call', node.token)
        if expected is not None and kind != expected:
            fail('S_TYPE', f'outcome contracts must match exactly: expected {expected}, found {kind}', node.token)
        node.type = Type(kind)
        return kind

    def is_result_value(self, node, scopes):
        if node.kind == 'name':
            return isinstance(self.lookup(scopes, node).type.root().name, OutcomeType)
        if node.kind == 'call':
            if node.value in self.domains:
                return False
            fn = self.functions.get(node.value)
            return isinstance(fn.result, OutcomeType) if fn else node.constructor_name in self.constructor_names
        return False

    def statements(self, statements, scopes, loop_depth, reuse_scope=False):
        scopes = scopes if reuse_scope else scopes + [{}]
        terminal = False
        for node in statements:
            if terminal:
                fail('S_UNSUPPORTED', 'unreachable statements are outside scalar-0', node.token)
            if node.kind in ('bind', 'assign'):
                value = node.children[0]
                if node.kind == 'bind':
                    if node.token.text in scopes[-1]:
                        fail('S_DUPLICATE', 'duplicate local binding', node.token)
                    kind = self.named_type(node.value, node.token) if node.value else Type()
                    node.binding = Binding(node.token.text, node.token, kind)
                else:
                    node.binding = self.lookup(scopes, node)
                expected = node.binding.type.root().name
                if is_byte_type(self,expected):
                    fail('S_VIEW','an incoming byte root cannot be rebound or assigned',node.token)
                if expected in self.resources:
                    fail('S_RESOURCE', 'owner custody cannot be replaced by assignment', node.token)
                if isinstance(expected, OutcomeType) or self.is_result_value(value, scopes):
                    if node.kind == 'assign' and not isinstance(expected, OutcomeType):
                        fail('S_TYPE', 'cannot assign a Result to a scalar binding', node.token)
                    self.result_value(value, scopes, expected if isinstance(expected, OutcomeType) else None)
                else:
                    self.expression(value, scopes)
                unify(node.binding.type, value.type, node.token); self.stored.append(value)
                if node.kind == 'bind':
                    scopes[-1][node.token.text] = node.binding
                    self.current.bindings.append(node.binding)
            elif node.kind == 'return':
                value = node.children[0]; kind = self.current.result
                if isinstance(kind, OutcomeType):
                    self.result_value(value, scopes, kind)
                    terminal = True
                    continue
                self.expression(value, scopes)
                unify(value.type, Type(kind), node.token)
                self.stored.append(value); terminal = True
            elif node.kind == 'if':
                condition, yes, no = node.children
                self.expression(condition, scopes); unify(condition.type, Type('Bool'), condition.token)
                a = self.statements(yes, scopes, loop_depth)
                b = self.statements(no, scopes, loop_depth)
                terminal = a and b
            elif node.kind == 'match':
                value = node.children[0]
                if value.kind == 'call' and value.value not in self.functions and value.constructor_name not in self.constructor_names:
                    fail('S_NAME', f'unknown function {value.value}', value.token)
                if not self.is_result_value(value, scopes):
                    fail('S_MATCH', 'match requires a Result local or helper call', value.token)
                result_kind = self.result_value(value, scopes, allow_owner=True)
                tags, exits = set(), []
                for arm in node.value:
                    payloads = result_kind.payloads(arm.token.text)
                    if payloads is None:
                        fail('S_MATCH', f'unknown alternative {arm.token.text} for {result_kind}', arm.token)
                    if arm.token.text in tags:
                        fail('S_MATCH', 'duplicate outcome match arm', arm.token)
                    if len(arm.value) != len(payloads):
                        fail('S_MATCH', f'{arm.token.text} requires {len(payloads)} payload bindings', arm.token)
                    tags.add(arm.token.text)
                    local = {}; arm.binding = []
                    for token, kind in zip(arm.value, payloads):
                        binding = None
                        if kind in self.resources and token.text == '_':
                            fail('S_RESOURCE', 'an acquired owner cannot be discarded', token)
                        if token.text != '_':
                            if token.text in local:
                                fail('S_DUPLICATE', 'duplicate pattern binding', token)
                            binding = Binding(token.text, token, Type(kind))
                            local[token.text] = binding
                            self.current.bindings.append(binding)
                        arm.binding.append(binding)
                    exits.append(self.statements(arm.children, scopes + [local], loop_depth, reuse_scope=True))
                required = {tag for tag, _ in result_kind.variants()}
                if tags != required:
                    fail('S_MATCH', 'missing outcome arms: ' + ', '.join(sorted(required - tags)), node.token)
                terminal = all(exits)
            elif node.kind == 'while':
                condition, body = node.children
                self.expression(condition, scopes); unify(condition.type, Type('Bool'), condition.token)
                self.statements(body, scopes, loop_depth + 1)
            elif node.kind in ('break', 'continue'):
                if not loop_depth:
                    fail('S_CONTROL', f'{node.kind} outside a loop', node.token)
                terminal = True
        return terminal

    def check_calls(self, name, path):
        if name in path:
            fail('S_UNSUPPORTED', 'recursive calls are outside scalar-0', self.functions[name].token)
        if len(path) >= 12:
            fail('S_LIMIT', 'inline call depth exceeds 12', self.functions[name].token)
        if name not in self.call_heights:
            self.call_heights[name] = 1 + max((self.check_calls(callee, path + [name])
                for callee in sorted(self.calls[name])), default=0)
        if len(path) + self.call_heights[name] > 12:
            fail('S_LIMIT', 'inline call depth exceeds 12', self.functions[name].token)
        return self.call_heights[name]

    def constant_value(self, node):
        if node.kind in ('int', 'bool'):
            node.constant = node.value
        elif node.kind == 'not' and node.children[0].constant is not None:
            node.constant = not node.children[0].constant
        elif node.kind == 'convert':
            if node.children[0].type.root().name == 'Bool':
                fail('S_TYPE', 'Bool cannot convert to a numeric domain', node.token)
            node.constant = node.children[0].constant
            self.check_constant_range(node)
        elif node.kind == 'binary':
            a, b = (c.constant for c in node.children)
            if a is not None and b is not None:
                operations = {'+': lambda: a+b, '-': lambda: a-b, '*': lambda: a*b,
                              '<': lambda: a<b, '<=': lambda: a<=b, '>': lambda: a>b,
                              '>=': lambda: a>=b, '==': lambda: a==b, '!=': lambda: a!=b,
                              '&&': lambda: a and b, '||': lambda: a or b}
                node.constant = operations[node.value]()
                self.check_constant_range(node)

    def check_constant_range(self, node):
        if node.constant is not None:
            name = node.type.root().name
            if name in self.domains:
                low, high = self.domains[name]
                if not low <= node.constant <= high:
                    fail('S_CONSTANT', f'constant is outside domain {name}', node.token)

    def host_entry(self, entry):
        fn = self.functions.get(entry)
        if fn is not None and fn.module_only:
            fail('S_ENTRY', f'{entry} carries an opaque resource; native entries require closed values', fn.token)
        if fn is None or not fn.public:
            fail('S_ENTRY', 'entry must name a public function', Token(entry, 1, 1))
        return fn

    def api(self, entry=None):
        functions = {n: f for n, f in self.functions.items() if f.public or f.module_only}
        resources = self.api_resource_names
        domains = self.domains
        if hasattr(self, 'api_domain_names'):
            domains = {name: bounds for name, bounds in domains.items() if name in self.api_domain_names}
        sums = self.sums
        if hasattr(self, 'api_sum_names'):
            sums = {name: kind for name, kind in sums.items() if name in self.api_sum_names}
        if entry is not None:
            if entry not in functions:
                fail('S_ENTRY', 'API selection must name a public function', Token(entry, 1, 1))
            functions = {entry: functions[entry]}
            fn = functions[entry]
            used, sums = set(), {}
            for kind in [fn.result, *(kind.root().name for kind in fn.parameter_types)]:
                if isinstance(kind, OutcomeType):
                    used.update(field for _, fields in kind.variants() for field in fields)
                    if isinstance(kind, SumType):
                        sums[kind.name] = kind
                else:
                    used.add(kind)
            domains = {name: bounds for name, bounds in domains.items() if name in used}
            resources = resources & used
        contract = {'profile': PROFILE, 'module': self.module,
                    'domains': {n: list(v) for n, v in sorted(domains.items())},
                    'functions': {n: {'parameters': [[t.text, k.root().name.api() if isinstance(k.root().name, OutcomeType) else k.root().name]
                                                      for (t, _), k in zip(f.params, f.parameter_types)],
                                      'result': f.result.api() if isinstance(f.result, OutcomeType) else f.result}
                                  for n, f in sorted(functions.items())}}
        if resources:
            contract['resources'] = sorted(resources)
        for name, fn in functions.items():
            if fn.module_only:
                contract['functions'][name]['surface_only'] = True
                if fn.modes:
                    contract['functions'][name]['access'] = dict(fn.modes)
            if any(is_byte_type(self,kind.root().name) for kind in fn.parameter_types):
                contract['profile']='scalar-0-internal-byte-views'
                contract['functions'][name]['access']=dict(fn.modes)
        if sums:
            contract['sums'] = {name: [[tag, list(types)] for tag, types in kind.variants()]
                                for name, kind in sorted(sums.items())}
        fingerprint = hashlib.sha256(json.dumps(contract, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
        return {**contract, 'fingerprint': fingerprint}


class Emitter:
    def __init__(self, checked, *, temporary_outputs=False, lazy_locals=False):
        if getattr(checked, '_ownership_validated', True) is False:
            raise ValueError('incomplete typed preparation cannot be emitted')
        self.checked = checked
        self.slots, self.lines, self.maps = [], [], []
        self.slot_types, self.owner_traps = {}, {}
        if lazy_locals and not temporary_outputs:
            raise ValueError('lazy scalar locals require normalized call outputs')
        self.lazy_locals = lazy_locals
        self.temporary_outputs = temporary_outputs
        self.temporary_words = set()
        self.labels, self.expansions = 0, 0
        self.result = self.slot()
        self.trap = self.label()
        self.returns = []

    def slot(self, kind='word'):
        if len(self.slots) >= 256:
            fail('S_LIMIT', 'generated slot budget exceeded', Token('', 1, 1))
        name = f'v{len(self.slots)}'; self.slots.append(name)
        self.slot_types[name] = getattr(self.checked, 'resource_core_names', {}).get(kind, kind)
        return name

    def output_word(self, token, *, call_local=True):
        slot = self.slot()
        if self.temporary_outputs and call_local:
            self.temporary_words.add(slot)
        else:
            # Lazy locals have no entry initialization. An ignored payload
            # still uses ordinary storage, including on repeated calls.
            if self.lazy_locals:
                self.emit(f'set {slot} 0', token)
            self.emit(f'drop {slot}', token)
        return slot

    def persistent_word(self, slot):
        return self.slot_types[slot] == 'word' and slot not in self.temporary_words

    def call_word_exit(self, plan, actuals, edge, token, value=None, destination=None):
        # Snapshot a selected output before ending its call-local lifetime.
        # Do this before any guard can branch to a common trap continuation.
        if value in self.temporary_words:
            if destination is None:
                raise ValueError('temporary payload needs an existing destination')
            self.emit(f'set {destination} {value}', token)
            value = destination
        for name, occupancy in zip(plan.formals, plan.occupancy):
            slot = actuals[name]
            if slot in self.temporary_words:
                if occupancy[edge]:
                    self.emit(f'drop {slot}', token)
            elif not occupancy[edge] and name not in (
                    getattr(plan, 'owner', None), getattr(plan, 'output_owner', None)):
                self.emit(f'set {slot} 0', token)
        return value

    def label(self):
        self.labels += 1
        return f'b{self.labels}'

    def emit(self, line, token=None):
        if len(self.lines) >= 8192:
            fail('S_LIMIT', 'generated instruction budget exceeded', token or Token('', 1, 1))
        self.lines.append(line)
        self.maps.append(None if token is None else [token.line, token.column, token.source])

    def mark(self, label):
        self.emit(label + ':')

    def guard(self, value, kind, token):
        low, high = (0, 1) if kind == 'Bool' else self.checked.domains[kind]
        if low:
            self.emit(f'le {low} {value} else {self.trap}', token)
        self.emit(f'le {value} {high} else {self.trap}', token)

    def expression(self, node, env):
        token = node.token
        if node.kind in ('int', 'bool'):
            return str(int(node.value))
        if node.kind == 'name':
            return env[node.binding]
        result = self.slot()
        if node.kind == 'call':
            self.call(node, env, result)
        elif node.kind == 'propagate':
            tag, payload = self.result_value(node.children[0], env)
            success, failure = self.label(), self.label()
            self.emit(f'eq {tag} 0 -> {success} {failure}', token)
            self.mark(failure)
            outputs, returned = self.returns[-1]
            self.copy_result(outputs, ('1', payload), token)
            self.emit(f'jump {returned}', token)
            self.mark(success)
            self.emit(f'set {result} {payload}', token)
        elif node.kind == 'convert':
            value = self.expression(node.children[0], env)
            self.emit(f'set {result} {value}', token)
            source_bounds = self.checked.domains.get(node.children[0].type.root().name)
            target = node.type.root().name
            low, high = self.checked.domains[target]
            # The operand has already run, including its entry/provider,
            # arithmetic and narrowing guards. Containment proves only this
            # final conversion; it must never bypass evaluation of the operand.
            if source_bounds is None or not (low <= source_bounds[0] and source_bounds[1] <= high):
                self.guard(result, target, token)
        elif node.kind == 'not':
            value = self.expression(node.children[0], env)
            self.emit(f'xor {result} {value} 1', token)
        else:
            op = node.value
            left = self.expression(node.children[0], env)
            if op in ('&&', '||'):
                right_label, done = self.label(), self.label()
                self.emit(f'set {result} {0 if op == "&&" else 1}', token)
                self.emit(f'eq {left} {1 if op == "&&" else 0} -> {right_label} {done}', token)
                self.mark(right_label)
                right = self.expression(node.children[1], env)
                self.emit(f'set {result} {right}', token); self.emit(f'jump {done}')
                self.mark(done)
            else:
                right = self.expression(node.children[1], env)
                if op in ('+', '-', '*'):
                    if op == '-':
                        self.emit(f'le {right} {left} else {self.trap}', token)
                    self.emit(f'{ {"+":"add", "-":"sub", "*":"mul"}[op]} {result} {left} {right}', token)
                    self.guard(result, node.type.root().name, token)
                else:
                    yes, no, done = self.label(), self.label(), self.label()
                    inst = {'==': 'eq', '!=': 'eq', '<': 'lt', '<=': 'le', '>': 'lt', '>=': 'le'}[op]
                    if op in ('>', '>='):
                        left, right = right, left
                    self.emit(f'{inst} {left} {right} -> {yes} {no}', token)
                    self.mark(yes); self.emit(f'set {result} {0 if op == "!=" else 1}'); self.emit(f'jump {done}')
                    self.mark(no); self.emit(f'set {result} {1 if op == "!=" else 0}'); self.emit(f'jump {done}')
                    self.mark(done)
        return result

    def call(self, node, env, result):
        args = []
        for child in node.children:
            if is_byte_type(self.checked,child.type.root().name):
                from .byte_calls import actual
                args.append(actual(self,child,env));continue
            if isinstance(child.type.root().name, OutcomeType):
                values = self.result_value(child, env)
                snapshots = tuple(self.slot() for _ in values)
                self.copy_result(snapshots, values, child.token)
                args.append(snapshots); continue
            if child.type.root().name in self.checked.resources:
                args.append(env[child.binding]); continue
            value = self.expression(child, env); snapshot = self.slot()
            self.emit(f'set {snapshot} {value}', child.token); args.append(snapshot)
        fn = self.checked.functions[node.value]
        if fn.body is None:
            self.library_call(fn, args, result, node.token)
        else:
            self.function(fn, args, result)

    def library_call(self, fn, args, result, token):
        plan = self.checked.externals[fn.name]
        if getattr(plan, 'structured', False):
            return self.outcome_library_call(fn, plan, args, result, token)
        actuals = dict(zip(plan.inputs, args))
        for value, kind in zip(args, fn.parameter_types):
            if kind.root().name not in self.checked.resources:
                self.guard(value, kind.root().name, token)
        for name, occupancy in zip(plan.formals, plan.occupancy):
            if not occupancy[0]:
                actuals[name] = self.output_word(token)
        good, bad, done = self.label(), self.label(), self.label()
        self.emit(f'call {plan.procedure} {" ".join(actuals[name] for name in plan.formals)} -> {good} {bad}', token)
        if getattr(plan, 'mode', None) == 'take':
            # Consumption precedes returned-payload guards on either exit.
            self.trap = self.owner_traps[actuals[plan.owner]][1]
        for tag, label, field, kind in ((0, good, plan.success, fn.result.ok),
                                       (1, bad, plan.error, fn.result.err)):
            self.mark(label)
            value = actuals[field] if field is not None else str(plan.constants[tag])
            value = self.call_word_exit(plan, actuals, tag + 1, token, value, result[1])
            self.guard(value, kind, token)
            self.copy_result(result, (str(tag), value), token)
            self.emit(f'jump {done}', token)
        self.mark(done)

    def outcome_library_call(self, fn, plan, args, result, token):
        actuals = dict(zip(plan.inputs, args))
        for value, kind in zip(args, fn.parameter_types):
            if not is_byte_type(self.checked,kind.root().name):
                self.guard(value, kind.root().name, token)
        for name, occupancy in zip(plan.formals, plan.occupancy):
            if not occupancy[0]:
                actuals[name] = self.output_word(token)
        good, bad, done = self.label(), self.label(), self.label()
        self.emit(f'call {plan.procedure} {" ".join(actuals[name] for name in plan.formals)} -> {good} {bad}', token)
        tags = [name for name, _ in fn.result.variants()]
        for name, label, edge, fields in (('Ok', good, 1, plan.success), ('Err', bad, 2, plan.error)):
            self.mark(label)
            # Every selected output must survive before any call-local word is
            # restored or dropped, including the separate temporary-word emitter.
            for destination, field in zip(result[1:], fields):
                self.emit(f'set {destination} {actuals[field]}', token)
            self.call_word_exit(plan, actuals, edge, token)
            self.emit(f'set {result[0]} {tags.index(name)}', token)
            for destination, kind in zip(result[1:], fn.result.payloads(name)):
                self.guard(destination, kind, token)
            for destination in result[1+len(fields):]:
                self.emit(f'set {destination} 0', token)
            self.emit(f'jump {done}', token)
        self.mark(done)

    def owner_match(self, node, env, result, returned, loop):
        call = node.children[0]
        fn = self.checked.functions[call.value]; plan = self.checked.externals[fn.name]
        ok_arm = next(a for a in node.value if a.token.text == 'Ok')
        err_arm = next(a for a in node.value if a.token.text == 'Err')
        # Keep a discarded payload in its existing word through the domain guard.
        ignored = plan.error if err_arm.binding[0] is None else None
        owner = env[ok_arm.binding[0]]
        actuals = {plan.owner: owner}
        for name, child in zip(plan.inputs, call.children):
            value = self.expression(child, env); snapshot = self.slot()
            self.emit(f'set {snapshot} {value}', child.token)
            self.guard(snapshot, child.type.root().name, child.token)
            actuals[name] = snapshot
        for name, occupancy in zip(plan.formals, plan.occupancy):
            if not occupancy[0] and name != plan.owner:
                actuals[name] = self.output_word(node.token, call_local=name != ignored)
        labels = {'Ok': self.label(), 'Err': self.label()}
        outer, cleanup, done = self.trap, self.label(), self.label()
        self.owner_traps[owner] = (cleanup, outer)
        self.emit(f'call {plan.procedure} {" ".join(actuals[n] for n in plan.formals)} -> {labels["Ok"]} {labels["Err"]}', node.token)
        falls, after = False, outer
        for arm in node.value:
            good = arm.token.text == 'Ok'; tag = 0 if good else 1
            self.mark(labels[arm.token.text]); self.trap = cleanup if good else outer
            value = (actuals[plan.error] if plan.error else str(plan.constants[1])) if not good else None
            destination = env[arm.binding[0]] if not good and arm.binding[0] is not None else None
            value = self.call_word_exit(plan, actuals, tag + 1, node.token, value, destination)
            if not good:
                self.guard(value, fn.result.err, arm.token)
                if arm.binding[0] is not None:
                    self.emit(f'set {env[arm.binding[0]]} {value}', arm.token)
            if self.statements(arm.children, env, result, returned, loop):
                after = self.trap
                self.emit(f'jump {done}'); falls = True
        self.owner_cleanup(owner, plan.nominal, cleanup, outer, node.token)
        # Generating the cleanup block must not restore an owner consumed on
        # every continuing arm. Terminal arms do not determine this join.
        self.trap = after
        if falls: self.mark(done)
        return falls

    def owner_cleanup(self, owner, nominal, cleanup, outer, token):
        # Modeled traps discard ordinary cleanup payloads without another guard.
        self.mark(cleanup); self.trap = outer
        finalizer = self.checked.resources[nominal].text
        finish = self.checked.externals[finalizer]
        args = {finish.owner: owner}
        for name in finish.formals:
            if name != finish.owner:
                args[name] = self.output_word(token)
        yes, no = self.label(), self.label()
        self.emit(f'call {finish.procedure} {" ".join(args[n] for n in finish.formals)} -> {yes} {no}', token)
        for index, label in ((1, yes), (2, no)):
            self.mark(label)
            self.call_word_exit(finish, args, index, token)
            self.emit(f'jump {outer}', token)

    def transition_match(self, node, env, result, returned, loop):
        call = node.children[0]
        fn = self.checked.functions[call.value]; plan = self.checked.externals[fn.name]
        actuals = {}
        for name, child in zip(plan.inputs, call.children):
            if name == plan.owner:
                actuals[name] = env[child.binding]
            else:
                value = self.expression(child, env); snapshot = self.slot()
                self.emit(f'set {snapshot} {value}', child.token)
                self.guard(snapshot, child.type.root().name, child.token)
                actuals[name] = snapshot
        input_cleanup, outer = self.owner_traps[actuals[plan.owner]]
        bindings = {arm.token.text: next(b for b in arm.binding if b is not None and
                    b.type.root().name in self.checked.resources) for arm in node.value}
        owner = env[bindings['Ok']]
        actuals[plan.output_owner] = owner
        ignored = {plan.success if arm.token.text == 'Ok' else plan.error
                   for arm in node.value if None in arm.binding}
        for name, occupancy in zip(plan.formals, plan.occupancy):
            if not occupancy[0] and name != plan.output_owner:
                actuals[name] = self.output_word(node.token, call_local=name not in ignored)
        labels = {'Ok': self.label(), 'Err': self.label()}
        cleanup, done = self.label(), self.label()
        self.owner_traps[owner] = (cleanup, outer)
        self.emit(f'call {plan.procedure} {" ".join(actuals[n] for n in plan.formals)} -> {labels["Ok"]} {labels["Err"]}', node.token)
        falls, after = False, outer
        for arm in node.value:
            tag = 0 if arm.token.text == 'Ok' else 1
            self.mark(labels[arm.token.text])
            # The old source binding has ended. Core may have returned a new
            # slot or retained the input; protect the selected owner before guards.
            retained = tag == 1 and plan.retained_error
            self.trap = input_cleanup if retained else cleanup
            selected_owner = actuals[plan.owner] if retained else owner
            branch_env = {**env, bindings[arm.token.text]: selected_owner}
            field = plan.success if tag == 0 else plan.error
            value = actuals[field] if field is not None else str(plan.constants[tag])
            destination = next((branch_env[binding] for binding, kind in
                zip(arm.binding, fn.result.payloads(arm.token.text))
                if binding is not None and kind not in self.checked.resources), None)
            value = self.call_word_exit(plan, actuals, tag + 1, node.token, value, destination)
            for binding, kind in zip(arm.binding, fn.result.payloads(arm.token.text)):
                if kind in self.checked.resources:
                    continue
                self.guard(value, kind, arm.token)
                if binding is not None:
                    self.emit(f'set {branch_env[binding]} {value}', arm.token)
            if self.statements(arm.children, branch_env, result, returned, loop):
                after = self.trap
                self.emit(f'jump {done}'); falls = True
        self.owner_cleanup(owner, plan.output_nominal, cleanup, outer, node.token)
        self.trap = after
        if falls: self.mark(done)
        return falls

    def imports(self):
        return ['import storage'] + ([f'import {self.checked.library.import_path}'] if self.checked.externals else [])

    def result_value(self, node, env, outputs=None):
        if node.kind == 'name':
            return env[node.binding]
        kind = node.type.root().name
        outputs = outputs or tuple(self.slot() for _ in range(kind.width))
        if node.kind == 'result':
            values = []
            for child in node.children:
                value = self.expression(child, env)
                self.guard(value, child.type.root().name, child.token)
                values.append(value)
            tag = [name for name, _ in kind.variants()].index(node.value)
            self.emit(f'set {outputs[0]} {tag}', node.token)
            for output, value in zip(outputs[1:], values + ['0'] * (kind.width - 1 - len(values))):
                self.emit(f'set {output} {value}', node.token)
        else:
            self.call(node, env, outputs)
        return outputs

    def copy_result(self, outputs, values, token):
        for output, value in zip(outputs, values):
            self.emit(f'set {output} {value}', token)

    def statements(self, statements, env, result, returned, loop=None):
        for node in statements:
            token = node.token
            if node.kind in ('bind', 'assign'):
                if isinstance(node.binding.type.root().name, OutcomeType):
                    outputs = env[node.binding]
                    values = self.result_value(node.children[0], env, outputs)
                    if values != outputs:
                        self.copy_result(outputs, values, token)
                    continue
                value = self.expression(node.children[0], env)
                self.guard(value, node.binding.type.root().name, token)
                self.emit(f'set {env[node.binding]} {value}', token)
            elif node.kind == 'return':
                if isinstance(result, tuple):
                    # Calls and constructors write directly into output slots.
                    values = self.result_value(node.children[0], env, result)
                    if values != result:
                        self.copy_result(result, values, token)
                    self.emit(f'jump {returned}', token)
                    return False
                value = self.expression(node.children[0], env)
                self.guard(value, node.children[0].type.root().name, token)
                self.emit(f'set {result} {value}', token)
                self.emit(f'jump {returned}', token)
                return False
            elif node.kind == 'if':
                condition, yes_body, no_body = node.children
                value = self.expression(condition, env)
                yes, no, done = self.label(), self.label(), self.label()
                self.emit(f'eq {value} 1 -> {yes} {no}', token)
                before = self.trap
                self.mark(yes); a = self.statements(yes_body, env, result, returned, loop)
                after_yes = self.trap
                if a: self.emit(f'jump {done}')
                self.trap = before
                self.mark(no); b = self.statements(no_body, env, result, returned, loop)
                if b: self.emit(f'jump {done}')
                if a: self.trap = after_yes
                if a or b: self.mark(done)
                else: return False
            elif node.kind == 'owner_match':
                if not self.owner_match(node, env, result, returned, loop):
                    return False
            elif node.kind == 'transition_match':
                if not self.transition_match(node, env, result, returned, loop):
                    return False
            elif node.kind == 'match':
                values = self.result_value(node.children[0], env)
                variants = node.children[0].type.root().name.variants()
                labels = {name: self.label() for name, _ in variants}
                done = self.label(); falls_through = False
                if len(variants) == 1:
                    self.emit(f'jump {labels[variants[0][0]]}', token)
                for index, (name, _) in enumerate(variants[:-1]):
                    last_test = index == len(variants) - 2
                    next_test = labels[variants[-1][0]] if last_test else self.label()
                    self.emit(f'eq {values[0]} {index} -> {labels[name]} {next_test}', token)
                    if not last_test:
                        self.mark(next_test)
                before, after = self.trap, self.trap
                for arm in node.value:
                    self.trap = before
                    self.mark(labels[arm.token.text])
                    for binding, payload in zip(arm.binding, values[1:]):
                        if binding is not None:
                            self.emit(f'set {env[binding]} {payload}', binding.token)
                    if self.statements(arm.children, env, result, returned, loop):
                        after = self.trap
                        self.emit(f'jump {done}')
                        falls_through = True
                self.trap = after
                if falls_through: self.mark(done)
                else: return False
            elif node.kind == 'while':
                before = self.trap
                header, body, done = self.label(), self.label(), self.label()
                self.emit(f'jump {header}'); self.mark(header)
                condition = self.expression(node.children[0], env)
                self.emit(f'eq {condition} 1 -> {body} {done}', token)
                self.mark(body)
                if self.statements(node.children[1], env, result, returned, (done, header)):
                    self.emit(f'jump {header}')
                # A returning body may consume its owner. The zero-iteration
                # path still has entry custody and must retain its cleanup.
                self.trap = before
                self.mark(done)
            elif node.kind in ('break', 'continue'):
                self.emit(f'jump {loop[0 if node.kind == "break" else 1]}', token)
                return False
        return True

    def function(self, fn, args, result):
        self.expansions += 1
        if self.expansions > 128:
            fail('S_LIMIT', 'call expansion budget exceeded', fn.token)
        parameters = dict(zip(fn.bindings, args))
        env = {binding: parameters[binding] if binding in parameters and (binding.type.root().name in self.checked.resources or is_byte_type(self.checked,binding.type.root().name))
               else tuple(self.slot() for _ in range(binding.type.root().name.width)) if isinstance(binding.type.root().name, OutcomeType)
               else self.slot(binding.type.root().name if binding.type.root().name in self.checked.resources else 'word') for binding in fn.bindings}
        for binding, value in zip(fn.bindings, args):
            if binding.type.root().name in self.checked.resources or is_byte_type(self.checked,binding.type.root().name):
                continue
            elif isinstance(binding.type.root().name, OutcomeType):
                self.copy_result(env[binding], value, binding.token)
            else:
                self.emit(f'set {env[binding]} {value}', binding.token)
                self.guard(env[binding], binding.type.root().name, binding.token)
        returned = self.label()
        # Nested inline calls must propagate to their own continuation.
        self.returns.append((result, returned))
        self.statements(fn.body, env, result, returned)
        self.returns.pop()
        self.mark(returned)

    def guard_outcome_inputs(self, fn, arguments):
        """Validate the complete canonical word contract at an exported boundary."""
        for (token, _), inferred, values in zip(fn.params, fn.parameter_types, arguments):
            kind = inferred.root().name
            if not isinstance(kind, OutcomeType):
                continue
            variants = kind.variants()
            self.emit(f'le {values[0]} {len(variants)-1} else {self.trap}', token)
            if len(values) == 1:
                continue
            done = self.label()
            for index, (_, fields) in enumerate(variants):
                if index + 1 < len(variants):
                    selected, next_case = self.label(), self.label()
                    self.emit(f'eq {values[0]} {index} -> {selected} {next_case}', token)
                    self.mark(selected)
                for value, field in zip(values[1:], fields):
                    self.guard(value, field, token)
                for value in values[1+len(fields):]:
                    self.emit(f'eq {value} 0 else {self.trap}', token)
                self.emit(f'jump {done}', token)
                if index + 1 < len(variants):
                    self.mark(next_case)
            self.mark(done)

    def program(self, entry, args):
        if self.checked.externals:
            fail('S_UNSUPPORTED', 'Core library calls require emit-core-export', Token('', 1, 1))
        fn = self.checked.host_entry(entry)
        if any(is_byte_type(self.checked,kind.root().name) for kind in fn.parameter_types):
            fail('S_VIEW','byte roots require a checked typed export',fn.token)
        if isinstance(fn.result, OutcomeType) or any(isinstance(kind.root().name, OutcomeType) for kind in fn.parameter_types):
            fail('S_UNSUPPORTED', 'outcome boundaries require emit-core-export; standalone execution is scalar-only', fn.token)
        if len(args) != len(fn.params):
            fail('S_INPUT', f'entry needs {len(fn.params)} input values', fn.token)
        values = []
        for arg, (_, kind) in zip(args, fn.params):
            if kind.text == 'Bool':
                if type(arg) is not bool:
                    fail('S_INPUT', 'Bool input requires JSON true or false', fn.token)
            elif type(arg) is not int or not 0 <= arg <= MAX_WORD:
                fail('S_INPUT', 'input is outside unsigned word transport', fn.token)
            values.append(str(int(arg)))
        self.function(fn, values, self.result)
        for slot in self.slots:
            if slot != self.result:
                self.emit(f'clear {slot}')
        self.emit('return ok'); self.mark(self.trap); self.emit('cleanup'); self.emit('return err')
        prefix = [f'# Generated by Vive Surface {PROFILE}; no resource operations.',
                  f'proc main in {" ".join(self.slots)} ok {self.result}:word err -']
        prefix += [f'  set {slot} 0' for slot in self.slots]
        body = [line if line.endswith(':') else '  ' + line for line in self.lines]
        source = '\n'.join(prefix + body + ['end', ''])
        mapping = [{'core_line': len(prefix)+i+1, 'line': pos[0], 'column': pos[1],
                    **({'source': pos[2]} if pos[2] is not None else {})}
                   for i, pos in enumerate(self.maps) if pos is not None]
        return source, mapping

    def program_export(self, entry, *, export_name=None):
        fn = self.checked.host_entry(entry)
        target = export_target(self.checked, export_name)
        outputs = (self.result, *(self.slot() for _ in range(fn.result.width - 1))) if isinstance(fn.result, OutcomeType) else (self.result,)
        arguments = [tuple(self.slot() for _ in range(kind.root().name.width))
                     if isinstance(kind.root().name, OutcomeType) else self.slot('bytes' if is_byte_type(self.checked,kind.root().name) else 'word')
                     for kind in fn.parameter_types]
        values = [slot for argument in arguments for slot in (argument if isinstance(argument, tuple) else (argument,))]
        self.guard_outcome_inputs(fn, arguments)
        self.function(fn, arguments, outputs if isinstance(fn.result, OutcomeType) else self.result)
        scratch = [slot for slot in self.slots if slot not in (*values, *outputs)]
        for slot in scratch:
            if not self.lazy_locals and self.persistent_word(slot):
                self.emit(f'drop {slot}')
        self.emit('return ok')
        self.mark(self.trap)
        for slot in scratch:
            if not self.lazy_locals and self.persistent_word(slot):
                self.emit(f'drop {slot}')
        for slot in outputs:
            self.emit(f'drop {slot}')
        self.emit('return err')
        inputs = ' '.join([*[f'{slot}:{self.slot_types[slot]}' for slot in values], *[f'{slot}?:word' for slot in outputs]])
        success = ' '.join([*values, *outputs])
        failure = ' '.join(values) or '-'
        prefix = [*self.imports(), '',
                  f'# Generated by Vive Surface {PROFILE}; direct scalar export.',
                  f'proc {target} in {inputs} ok {success} err {failure}']
        if scratch:
            prefix.append('  locals ' + ' '.join(f'{slot}:{self.slot_types[slot]}' for slot in scratch))
        prefix += [f'  set {slot} 0' for slot in self.slots if slot not in values and self.persistent_word(slot)
                   and (not self.lazy_locals or slot in outputs)]
        body = [line if line.endswith(':') else '  ' + line for line in self.lines]
        source = '\n'.join(prefix + body + ['end', ''])
        mapping = [{'core_line': len(prefix)+i+1, 'line': pos[0], 'column': pos[1],
                    **({'source': pos[2]} if pos[2] is not None else {})}
                   for i, pos in enumerate(self.maps) if pos is not None]
        return source, mapping


def compile_source(source, entry, args):
    checked = Checked(source)
    core, mapping = Emitter(checked).program(entry, args)
    return core, mapping, checked.api()
