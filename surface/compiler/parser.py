"""Parse Surface source into declarations and located syntax nodes."""
import re

from .model import (CoreTarget, Forwarding, Function, HostType, MAX_NUMERIC, Node,
                    RecordType, ResultType, SumType, Token, fail)


# Trivia is the only matched text that can contain a newline.
TOKEN = re.compile(r'(\s+|//[^\n]*|/\*[\s\S]*?\*/)|0x[0-9a-fA-F](?:_?[0-9a-fA-F])*|[0-9](?:_?[0-9])*|[A-Za-z_][A-Za-z_0-9]*|\+%|-%|\*%|:=|->|=>|\.\.|==|!=|<<|>>|<=|>=|&&|\|\||[{}();,:.+*<>=!?/%&|^\[\]-]')


def lex(source, source_name=None):
    if len(source.encode()) > 65536:
        fail('S_LIMIT', 'source exceeds the 64 KiB development budget', Token('', 1, 1, source_name))
    tokens, offset, line, column = [], 0, 1, 1
    for match in TOKEN.finditer(source):
        if match.start() != offset:
            break
        text = match[0]
        offset = match.end()
        if match.lastindex:
            newline = text.rfind('\n')
            if newline >= 0:
                line += text.count('\n')
                column = len(text) - newline
                continue
        else:
            tokens.append(Token(text, line, column, source_name))
            if len(tokens) > 8192:
                fail('S_LIMIT', 'token budget exceeded', tokens[-1])
        column += len(text)
    if offset != len(source):
        fail('S_SYNTAX', 'unexpected character or unsupported literal', Token(source[offset], line, column, source_name))
    tokens.append(Token('<eof>', line, column, source_name))
    return tokens


DECLARATION_HEADS = {'module', 'import', 'pub', 'domain', 'sum', 'resource'}
RESERVED = DECLARATION_HEADS | set('type record interface impl const view edit take using return if else while for parallel in match scope break continue unsafe spawn await true false'.split())
# '..' remains a contextual range/window separator, not an expression value.
PRECEDENCE = {'||': 1, '&&': 2, '==': 3, '!=': 3, '<': 4, '<=': 4,
              '>': 4, '>=': 4, '|': 6, '^': 7, '&': 8,
              '<<': 9, '>>': 9, '+': 10, '-': 10, '+%': 10, '-%': 10, '*%': 11, '*': 11, '/': 11, '%': 11}


class Parser:
    def __init__(self, source, *, allow_imports=False, source_name=None, experimental_nested=False,
                 experimental_lexical=False, experimental_byte_views=False, package_interface=False,
                 implementations=None):
        self.tokens = lex(source, source_name)
        self.parsed_module = None
        self.pos, self.depth = 0, 0
        self.allow_imports = allow_imports
        self.package_interface = package_interface
        self.implementations = implementations
        self.implemented = set()
        self.provider_targets = set()
        self.experimental_nested = experimental_nested
        self.experimental_lexical = experimental_lexical
        self.experimental_byte_views = experimental_byte_views
        self.imports, self.public, self.declaration_tokens = [], set(), {}
        self.records = {}
        self.record_syntax = any(token.text in ('record', 'host') for token in self.tokens)
        self.sums = {}
        self.sum_tokens = {}
        self.resources = {}
        self.core_projection_groups = []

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

    def at_core_group(self):
        return self.token.text == 'core' and self.tokens[self.pos + 1].text == '{'

    def accept_block_end(self, opening):
        token = self.token
        if token.text == '<eof>' or token.text in DECLARATION_HEADS or self.at_core_group():
            boundary = 'end of input' if token.text == '<eof>' else repr(token.text)
            fail('S_SYNTAX', f"expected '}}' before {boundary} (block opened at {opening.line}:{opening.column})", token)
        return self.accept('}')

    def name(self):
        token = self.token
        if not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', token.text) or token.text in RESERVED:
            fail('S_SYNTAX', 'expected an identifier', token)
        return self.take()

    def role_bindings(self, duplicate_message='duplicate explicit role binding'):
        self.take('(')
        bindings = {}
        if self.token.text != ')':
            while True:
                formal = self.name()
                self.take(':')
                actual = self.name()
                if formal.text in bindings:
                    fail('S_DUPLICATE', duplicate_message, formal)
                bindings[formal.text] = actual.text
                if not self.accept(','):
                    break
        self.take(')')
        return bindings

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
        if self.token.text == 'host':
            following = self.tokens[self.pos + 1]
            if (re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', following.text) and
                    following.text not in RESERVED):
                self.take('host')
                name = self.reference()
                if self.token.text in ('[', '<'):
                    fail('S_UNSUPPORTED', 'host types require a monomorphic reference', self.token)
                return HostType(name.text)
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

    def effect_annotation(self):
        """An explicit signature declaration, without any execution authority."""
        if not self.accept('!'):
            return None
        self.take('{')
        effects = []
        if not self.accept('}'):
            while True:
                effect = self.take()
                if effect.text != 'spawn':
                    fail('S_EFFECT', f'unknown effect {effect.text}', effect)
                if effect.text in effects:
                    fail('S_EFFECT', f'duplicate effect {effect.text}', effect)
                effects.append(effect.text)
                if self.accept('}'):
                    break
                self.take(',')
        if self.token.text == '!':
            fail('S_EFFECT', 'function signature has more than one effect annotation', self.token)
        return tuple(effects)

    def exit_projection(self):
        if not self.package_interface or not self.accept('exits'):
            return None
        def names():
            if not self.accept('('):
                return ()
            values = []
            if self.token.text != ')':
                values.append(self.name().text)
                while self.accept(','):
                    values.append(self.name().text)
            self.take(')')
            return tuple(values)
        result = {}
        for i in range(2):
            if i:
                self.take(',')
            edge = self.take()
            if edge.text not in ('ok', 'err') or edge.text in result:
                fail('S_SIGNATURE', 'expected one ok and one err exit', edge)
            live = names()
            self.take('=')
            tag = self.name().text
            payload = names()
            if len(set(live)) != len(live) or set(live) != set(payload):
                fail('S_SIGNATURE', 'constructor fields must come from the live outputs of this exit', edge)
            result[edge.text] = (live, tag, payload)
        return result

    def parse(self):
        if self.parsed_module is not None:
            return self.parsed_module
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
            if self.at_core_group():
                if public:
                    fail('S_UNSUPPORTED', 'checked Core projection groups must remain private', start)
                marker = self.take('core'); self.take('{')
                members = [self.name()]
                while self.accept(','):
                    members.append(self.name())
                self.take('}'); self.take('->'); result = self.type_name()
                end = self.take(';')
                for name in members:
                    if name.text in declared:
                        fail('S_DUPLICATE', f'duplicate declaration {name.text}', name)
                    declared.add(name.text)
                    self.declaration_tokens[name.text] = name
                    functions[name.text] = Function(name.text, name, False, [], result, None)
                self.core_projection_groups.append(dict(members=tuple(members), result=result,
                                                        start=marker, end=end))
                continue
            if self.implementations is not None and self.accept('implements'):
                name = self.name()
                shared = self.implementations.get(name.text)
                if shared is None:
                    fail('S_SIGNATURE', f'no declaration for {name.text}', name)
                self.take('(')
                params = []
                if self.token.text != ')':
                    params.append(self.name())
                    while self.accept(','):
                        params.append(self.name())
                self.take(')')
                if len(params) != len(shared.params):
                    fail('S_SIGNATURE', f'{name.text} expects {len(shared.params)} parameters', name)
                opening = self.token
                body = self.block()
                obj = shared.function(name, params, body)
                self.implemented.add(name.text)
                obj.body_span = (opening, self.tokens[self.pos-1])
                public = shared.public
                target = functions
            elif self.accept('domain'):
                name = self.name(); self.take('=')
                low = (-1 if self.accept('-') else 1) * self.integer()
                self.take('..')
                high = (-1 if self.accept('-') else 1) * self.integer()
                self.take(';')
                if low > high:
                    fail('S_DOMAIN', 'domain lower bound exceeds upper bound', name)
                if ((low < 0 and (low < -(1 << 63) or high > (1 << 63) - 1)) or
                        (low >= 0 and high > MAX_NUMERIC)):
                    fail('S_UNSUPPORTED', 'domain exceeds its signed or unsigned word carrier', name)
                obj = (low, high)
                target = domains
            elif self.accept('resource'):
                name = self.name()
                finalizer = self.name() if self.accept('using') else None
                self.take(';')
                obj = finalizer; target = self.resources
            elif self.accept('record'):
                name = self.name()
                if self.token.text == '[':
                    fail('S_UNSUPPORTED', 'scalar records require monomorphic declarations', name)
                self.take('{'); fields = []
                while self.token.text != '}':
                    if self.token.text == 'pub':
                        fail('S_UNSUPPORTED', 'explicit field visibility is outside this record profile', self.token)
                    field = self.name(); self.take(':'); kind = self.type_name(); self.take(';')
                    if any(previous == field.text for previous, _ in fields):
                        fail('S_DUPLICATE', 'duplicate record field', field)
                    fields.append((field.text, kind))
                self.take('}')
                if not fields:
                    fail('S_UNSUPPORTED', 'empty scalar records are outside this slice', name)
                obj = RecordType(name.text, tuple(fields)); target = self.records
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
                        if self.token.text == ')':
                            fail('S_SYNTAX', 'nullary alternatives omit parentheses in declarations', self.token)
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
                    effect_token = self.token
                    declared_effects = self.effect_annotation()
                    projection = self.exit_projection()
                    if declared_effects is not None and not self.package_interface and self.token.text in ('=', ';'):
                        fail('S_EFFECT', 'effect annotations require an ordinary function body', effect_token)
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
                        self.provider_targets.add(target.text)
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
                    obj.declared_effects = declared_effects
                    obj.exit_projection = projection
                target = functions
            if name.text in declared:
                fail('S_DUPLICATE', f'duplicate declaration {name.text}', name)
            declared.add(name.text); target[name.text] = obj
            self.declaration_tokens[name.text] = name
            if public:
                self.public.add(name.text)
        self.parsed_module = module, domains, functions
        if not functions and not self.allow_imports:
            fail('S_ENTRY', 'module has no function', self.token)
        return self.parsed_module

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
        opening = self.take('{'); statements = []
        while not self.accept_block_end(opening):
            statements.append(self.statement())
        self.depth -= 1
        return statements

    def pattern_payloads(self):
        payloads = []
        if self.accept('('):
            if self.token.text == ')':
                fail('S_SYNTAX', 'nullary patterns use the bare alternative name, without parentheses', self.token)
            payloads.append(self.name())
            while self.accept(','):
                payloads.append(self.name())
            self.take(')')
        return payloads

    def statement(self):
        token = self.token
        if self.accept('scope'):
            group = self.name()
            return Node('task_scope', token, value=group, children=self.block())
        if self.accept('view'):
            name = self.name(); self.take(':=')
            value = self.expression(); self.take(';')
            return Node('host_capture', name, children=[value])
        if self.accept('('):
            names = [self.name()]
            if not self.accept(','):
                fail('S_SYNTAX', 'record bindings require a comma, including a singleton', self.token)
            while self.token.text != ')':
                names.append(self.name())
                if not self.accept(','):
                    break
            self.take(')'); self.take(':=')
            value = self.expression(); self.take(';')
            return Node('record_bind', token, value=names, children=[value])
        if self.accept('return'):
            if self.accept(';'):
                return Node('refuse', token)
            value = self.expression(); self.take(';')
            return Node('return', token, children=[value])
        if self.accept('match'):
            value = self.expression(); opening = self.take('{'); arms = []
            while not self.accept_block_end(opening):
                tag = self.name()
                payloads = self.pattern_payloads()
                self.take('=>')
                arms.append(Node('arm', tag, value=payloads, children=self.block()))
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
        if self.accept('for'):
            index = self.name()
            self.take('in'); self.take('0'); self.take('..')
            bound = self.expression()
            return Node('for', token, value=index, children=[bound, self.block()])
        if token.text in ('break', 'continue'):
            self.take(); self.take(';'); return Node(token.text, token)
        if token.text in RESERVED or token.text == '{':
            fail('S_UNSUPPORTED', 'statement is outside scalar-0', token)
        name = self.name(); annotation = None
        if self.accept('['):
            index = self.expression(); self.take(']'); self.take('=')
            value = self.expression(); self.take(';')
            return Node('byte_store', name, children=[index, value])
        if self.accept('.'):
            field = self.name()
            if self.token.text == '.':
                fail('S_UNSUPPORTED', 'field replacement accepts one declared field', self.token)
            if self.token.text != '=':
                fail('S_UNSUPPORTED', 'dotted statement is outside field replacement', self.token)
            self.take('=')
            value = self.expression(); self.take(';')
            return Node('field_assign', name, value=field, children=[value])
        if self.token.text == '(':
            payloads = self.pattern_payloads()
            self.take(':=')
            value = self.expression(); self.take('else')
            return Node('pattern_bind', name, value=payloads, children=[value, self.block()])
        if self.accept(':'):
            annotation = self.type_name()
        if self.accept(':='):
            kind = 'bind'
        else:
            if annotation:
                fail('S_SYNTAX', 'type annotation requires a binding', name)
            self.take('='); kind = 'assign'
        value = self.expression()
        if kind == 'bind' and annotation is None and self.accept('else'):
            return Node('pattern_bind', name, value=[], children=[value, self.block()])
        self.take(';')
        return Node(kind, name, value=annotation, children=[value])

    def expression(self, minimum=0, depth=0):
        if depth > 48:
            fail('S_LIMIT', 'expression nesting budget exceeded', self.token)
        token = self.token
        if self.accept('spawn'):
            group = self.name()
            left = Node('task_spawn', token, value=group, children=self.block())
        elif self.accept('await'):
            left = Node('task_await', token, children=[self.expression(max(PRECEDENCE.values()) + 1, depth + 1)])
        elif self.accept('!'):
            left = Node('not', token, children=[self.expression(max(PRECEDENCE.values()) + 1, depth + 1)])
        elif self.accept('-'):
            operand = self.expression(max(PRECEDENCE.values()) + 1, depth + 1)
            left = (Node('int', token, value=-operand.value) if operand.kind == 'int' and operand.value >= 0
                    else Node('neg', token, children=[operand]))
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
            if self.record_syntax and left.kind == 'name' and '.' in name.text:
                parts = name.text.split('.')
                root = Token(parts[0], name.line, name.column, name.source)
                left = Node('name', root, value=parts[0])
                for field in parts[1:]:
                    token = Token(field, name.line, name.column, name.source)
                    left = Node('field', token, value=field, children=[left])
        while True:
            if self.accept('.'):
                field = self.name()
                left = Node('field', field, value=field.text, children=[left])
            elif self.experimental_byte_views and self.accept('['):
                first = self.expression(0, depth + 1)
                if self.accept('..'):
                    last = self.expression(0, depth + 1); self.take(']')
                    left = Node('byte_window', left.token, children=[left, first, last])
                    # Existing byte windows end this postfix phase. Only the
                    # new index form can continue into fields or another index.
                    break
                self.take(']')
                left = Node('host_index', left.token, children=[left, first])
            else:
                break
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
