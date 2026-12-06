#!/usr/bin/env python3
"""EBNF/reference-example syntax probe. This does not type-check or lower Surface."""
from collections import defaultdict, deque
import ast
import re

EXTERNAL = {'IDENT', 'INT', 'FLOAT', 'STRING', 'BYTE-STRING', 'CORE-NAME', 'C-BASE', 'GROUP-NAME', 'GROUP-TAIL', 'FRAGMENT-TOKEN', 'NEWLINE', 'INDENT', 'DEDENT'}
GROUP_PREFIXES = {'read', 'order', 'repr', 'align', 'allocator', 'anchored', 'paired', 'vtable'}
C_BASE_EXCLUDED = {
    'auto', 'break', 'case', 'const', 'continue', 'default', 'do', 'else', 'enum', 'extern',
    'for', 'goto', 'if', 'inline', 'register', 'restrict', 'return', 'sizeof', 'static',
    'struct', 'switch', 'typedef', 'union', 'volatile', 'while', '_Alignas', '_Alignof',
    '_Atomic', '_Bool', '_Complex', '_Generic', '_Imaginary', '_Noreturn', '_Static_assert', '_Thread_local',
}
META = re.compile(r'\s+|\(\*[\s\S]*?\*\)|"(?:[^"\\]|\\.)*"|[A-Za-z_][A-Za-z_0-9-]*|[=;,|{}\[\]()]')
SOURCE = re.compile(r'\s+|#[^\n]*|`(?:[^`\\\n]|\\[^\n])*`|@|//[^\n]*|/\*[\s\S]*?\*/|"(?:[^"\\\n]|\\(?:["\\nrt0]|x[0-9A-Fa-f]{2}|u\{[0-9A-Fa-f]+\}))*"|(?:[0-9](?:_?[0-9])*\.[0-9](?:_?[0-9])*(?:[eE][+-]?[0-9](?:_?[0-9])*)?|[0-9](?:_?[0-9])*[eE][+-]?[0-9](?:_?[0-9])*)|0x[0-9A-Fa-f](?:_?[0-9A-Fa-f])*|[0-9](?:_?[0-9])*|[A-Za-z_][A-Za-z_0-9]*|\+%|-%|\*%|:=|->|=>|<<%|>>%|<<|>>|<=|>=|==|!=|&&|\|\||\.\.|[{}()\[\];:,.+*/%!=<>?&^|\-]')


def string_kind(word):
    """Classify a quoted spelling after SOURCE checks each escape's shape."""
    has_bytes = False
    has_scalars = False
    for digits, escape in re.findall(r'\\(?:u\{([0-9A-Fa-f]+)\}|(.))', word):
        if digits:
            scalar = int(digits, 16)
            if scalar > 0x10FFFF or 0xD800 <= scalar <= 0xDFFF:
                raise ValueError('invalid Unicode scalar in source string')
            has_scalars = True
        elif escape == 'x':
            has_bytes = True
    if has_bytes and has_scalars:
        raise ValueError('mixed byte and scalar escapes in source string')
    if has_bytes:
        return 'BYTE-STRING'
    if has_scalars:
        return 'STRING'
    return 'quoted'


def pieces(pattern, text):
    at = 0
    while at < len(text):
        match = pattern.match(text, at)
        if not match:
            raise ValueError(f'unrecognized token at offset {at}: {text[at:at+24]!r}')
        yield at, match.group()
        at = match.end()


def scan(pattern, text, skip):
    return [word for _, word in pieces(pattern, text) if not skip(word)]


def table_start(tokens, index):
    line, indent, (_, word) = tokens[index]
    if word != 'static':
        return False
    head = [t[2][1] for t in tokens[index:index+5]]
    if len(head) < 3 or head[1] != 'for':
        return False
    source = index + 4
    if head[2] == '(':
        close = index + 3
        while close < len(tokens) and tokens[close][2][1] != ')':
            close += 1
        source = close + 2
    if source >= len(tokens) or tokens[source - 1][2][1] != 'in' or tokens[source][2][1] != '[':
        return False
    if indent:
        return True
    while index + 1 < len(tokens) and tokens[index + 1][0] == line:
        index += 1
    return tokens[index][2][1] == '['


def layout(tokens):
    words, levels = [], [0]
    table = False
    for index, (line, indent, token) in enumerate(tokens):
        if not index or line != tokens[index-1][0]:
            # Table items can cross physical lines. The two bracket
            # boundaries determine whether a final comma is possible.
            if index and (not table or words[-1][1] == '[' or token[1] == ']'):
                words.append(('NEWLINE', ''))
            if not table:
                if indent > levels[-1]:
                    levels.append(indent)
                    words.append(('INDENT', ''))
                while indent < levels[-1]:
                    levels.pop()
                    words.append(('DEDENT', ''))
                if levels[-1] != indent:
                    raise ValueError('inconsistent indentation')
                table = table_start(tokens, index)
        words.append(token)
        if token[1] == ']':
            table = False
    if tokens:
        words.append(('NEWLINE', ''))
    words.extend(('DEDENT', '') for level in levels[1:])
    return words


class Grammar:
    def __init__(self, text):
        self.tokens = scan(META, text, lambda s: s.isspace() or s.startswith('(*'))
        self.index = 0
        self.rules = defaultdict(list)
        self.serial = 0
        self.declared = set()
        while self.index < len(self.tokens):
            name = self.take()
            if not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9-]*', name) or name in self.declared:
                raise ValueError(f'invalid or duplicate grammar production: {name}')
            self.declared.add(name)
            self.take('=')
            self.rules[name].extend(self.expression())
            self.take(';')
        used = {symbol for alternatives in self.rules.values() for rhs in alternatives for symbol in rhs if isinstance(symbol, str)}
        missing = used - set(self.rules) - EXTERNAL
        if missing:
            raise ValueError(f'undefined grammar productions: {sorted(missing)}')
        if 'program' not in self.rules:
            raise ValueError('grammar needs a program production')
        # S-LEX-001 lists one quoted word per alternative for IDENT.
        self.keywords = {word for ((_, word),) in self.rules.get('reserved-word', ())}
        self.nullable = set()
        changed = True
        while changed:
            prior = len(self.nullable)
            for lhs, alternatives in self.rules.items():
                if any(all(isinstance(s, str) and s in self.nullable for s in rhs) for rhs in alternatives):
                    self.nullable.add(lhs)
            changed = len(self.nullable) != prior

    def take(self, expected=None):
        if self.index >= len(self.tokens):
            raise ValueError('incomplete EBNF')
        value = self.tokens[self.index]
        if expected and value != expected:
            raise ValueError(f'expected {expected!r}, got {value!r}')
        self.index += 1
        return value

    def expression(self):
        alternatives = [self.sequence()]
        while self.index < len(self.tokens) and self.tokens[self.index] == '|':
            self.take('|')
            alternatives.append(self.sequence())
        return alternatives

    def sequence(self):
        result = [self.factor()]
        while self.index < len(self.tokens) and self.tokens[self.index] == ',':
            self.take(',')
            result.append(self.factor())
        return tuple(result)

    def factor(self):
        token = self.take()
        if token.startswith('"'):
            return ('literal', ast.literal_eval(token))
        if token in ('[', '{', '('):
            alternatives = self.expression()
            self.take({'[':']', '{':'}', '(':')'}[token])
            self.serial += 1
            name = f'@group{self.serial}'
            self.rules[name].extend(alternatives)
            if token == '[':
                self.rules[name].append(())
            elif token == '{':
                self.rules[name] = [rhs + (name,) for rhs in alternatives] + [()]
            return name
        if not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9-]*', token):
            raise ValueError(f'invalid EBNF factor: {token}')
        return token

    def located(self, source):
        first = 0
        for pos, word in pieces(SOURCE, source):
            if word.isspace() or word.startswith(('#', '//', '/*')):
                newline = word.rfind('\n')
                if newline >= 0:
                    first = pos + newline + 1
                continue
            if word == '/' and source.startswith('/*', pos):
                raise ValueError(f'unterminated block comment at offset {pos}')
            column = pos - first
            if word == '>>':
                # The same spelling closes nested type arguments or shifts.
                yield first, column, ('literal', '>')
                yield first, column, ('shift-tail', '>')
                continue
            if word.startswith('"'):
                kind = string_kind(word)
            elif re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', word) and word not in self.keywords:
                kind = 'IDENT'
            elif re.fullmatch(r'0x[0-9A-Fa-f_]+|[0-9][0-9_]*', word):
                kind = 'INT'
            elif word[0].isdigit():
                kind = 'FLOAT'
            else:
                kind = 'literal'
            yield first, column, (kind, word)

    def lex(self, source):
        return [token for _, _, token in self.located(source)]

    def accepts(self, source):
        """Earley recognition over the EBNF and located tokens."""
        tokens = list(self.located(source))
        head = [t[2][1] for t in tokens[:2]]
        braced = head[:1] == ['module'] or head == ['frame', 'module']
        words = [t for _, _, t in tokens] if braced else layout(tokens)
        charts = [set() for _ in range(len(words) + 1)]
        start = ('@start', ('program',), 0, 0)
        charts[0].add(start)
        processed = 0
        for position, chart in enumerate(charts):
            pending = deque(chart)

            def add(state):
                if state not in chart:
                    chart.add(state)
                    pending.append(state)

            while pending:
                lhs, rhs, dot, origin = pending.popleft()
                processed += 1
                if processed > 1_000_000:
                    raise ValueError('spec grammar probe exceeded its state budget')
                if dot == len(rhs):
                    for parent, body, cursor, at in tuple(charts[origin]):
                        if cursor < len(body) and body[cursor] == lhs:
                            add((parent, body, cursor + 1, at))
                    continue
                symbol = rhs[dot]
                if isinstance(symbol, str) and symbol in self.rules:
                    for body in self.rules[symbol]:
                        add((symbol, body, 0, position))
                    if symbol in self.nullable:
                        add((lhs, rhs, dot + 1, origin))
                elif position < len(words):
                    kind, value = words[position]
                    if symbol == ('literal', '>>') and value == '>' and words[position+1:position+2] == [('shift-tail', '>')]:
                        charts[position + 2].add((lhs, rhs, dot + 1, origin))
                    if kind == 'quoted' and symbol in ('STRING', 'BYTE-STRING'):
                        matches = True
                    elif symbol == 'FRAGMENT-TOKEN':
                        matches = kind not in ('NEWLINE', 'INDENT', 'DEDENT') and value not in (';', '(', ')', '[', ']', '{', '}')
                    elif symbol in ('GROUP-NAME', 'GROUP-TAIL'):
                        matches = (re.fullmatch(r'[A-Za-z_][A-Za-z_0-9-]*', value) and value != 'derive'
                                   and (symbol == 'GROUP-TAIL' or value not in GROUP_PREFIXES))
                    elif symbol == 'CORE-NAME':
                        matches = value.startswith('`') or re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', value)
                    elif symbol == 'C-BASE':
                        matches = re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', value) and value not in C_BASE_EXCLUDED
                    else:
                        matches = kind == symbol if isinstance(symbol, str) else value == symbol[1]
                    if matches:
                        charts[position + 1].add((lhs, rhs, dot + 1, origin))
        accepted = ('@start', ('program',), 1, 0) in charts[-1]
        if not accepted:
            furthest = max(i for i, chart in enumerate(charts) if chart)
            near = words[furthest:furthest+4]
            raise ValueError(f'Surface candidate syntax rejected near token {furthest}: {near}')
        return {'tokens': len(words), 'states': processed}
