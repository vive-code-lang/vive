#!/usr/bin/env python3
"""EBNF/reference-example syntax probe. This does not type-check or lower Surface."""
from collections import defaultdict
import ast
import re
from typing import NamedTuple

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


class SourceError(ValueError):
    def __init__(self, offset, message):
        super().__init__(message)
        self.offset = offset


class Token(NamedTuple):
    line_start: int
    offset: int
    kind: str
    text: str

    def newline(self):
        return Token(self.line_start, self.offset + len(self.text), 'NEWLINE', '')


def string_kind(word, offset):
    """Classify a quoted spelling after SOURCE checks each escape's shape."""
    has_bytes = False
    has_scalars = False
    for digits, escape in re.findall(r'\\(?:u\{([0-9A-Fa-f]+)\}|(.))', word):
        if digits:
            scalar = int(digits, 16)
            if scalar > 0x10FFFF or 0xD800 <= scalar <= 0xDFFF:
                raise SourceError(offset, 'invalid Unicode scalar in source string')
            has_scalars = True
        elif escape == 'x':
            has_bytes = True
    if has_bytes and has_scalars:
        raise SourceError(offset, 'mixed byte and scalar escapes in source string')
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
            raise SourceError(at, f'unrecognized token at offset {at}: {text[at:at+24]!r}')
        yield at, match.group()
        at = match.end()


def scan(pattern, text, skip):
    return [word for _, word in pieces(pattern, text) if not skip(word)]


def table_start(tokens, index):
    token = tokens[index]
    if token.text != 'static':
        return False
    head = tokens[index:index+3]
    if len(head) < 3 or head[1].text != 'for':
        return False
    source = index + 4
    if head[2].text == '(':
        close = index + 3
        while close < len(tokens) and tokens[close].text != ')':
            close += 1
        source = close + 2
    if source >= len(tokens) or tokens[source - 1].text != 'in' or tokens[source].text != '[':
        return False
    if token.offset > token.line_start:
        return True
    while index + 1 < len(tokens) and tokens[index + 1].line_start == token.line_start:
        index += 1
    return tokens[index].text == '['


def layout(tokens):
    words, levels = [], [0]
    table = False
    for index, token in enumerate(tokens):
        if not index or token.line_start != tokens[index-1].line_start:
            # Table items can cross physical lines. The two bracket
            # boundaries determine whether a final comma is possible.
            if index and (not table or words[-1].text == '[' or token.text == ']'):
                words.append(words[-1].newline())
            if not table:
                indent = token.offset - token.line_start
                if indent > levels[-1]:
                    levels.append(indent)
                    words.append(Token(token.line_start, token.offset, 'INDENT', ''))
                while indent < levels[-1]:
                    levels.pop()
                    words.append(Token(token.line_start, token.offset, 'DEDENT', ''))
                if levels[-1] != indent:
                    raise SourceError(token.offset, 'inconsistent indentation')
                table = table_start(tokens, index)
        words.append(token)
        if token.text == ']':
            table = False
    if tokens:
        end = tokens[-1].newline()
        words.append(end)
        words.extend(Token(end.line_start, end.offset, 'DEDENT', '') for _ in levels[1:])
    return words


def terminals(words, position):
    """Map each terminal matching this token to the position after it."""
    _, _, kind, value = words[position]
    end = position + 1
    matches = {kind: end, ('literal', value): end}
    if value == '>' and end < len(words) and words[end].kind == 'shift-tail':
        matches['literal', '>>'] = end + 1
    if kind == 'quoted':
        matches['STRING'] = matches['BYTE-STRING'] = end
    if kind not in ('NEWLINE', 'INDENT', 'DEDENT') and value not in (';', '(', ')', '[', ']', '{', '}'):
        matches['FRAGMENT-TOKEN'] = end
    if re.fullmatch(r'[A-Za-z_][A-Za-z_0-9-]*', value) and value != 'derive':
        matches['GROUP-TAIL'] = end
        if value not in GROUP_PREFIXES:
            matches['GROUP-NAME'] = end
    if re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', value):
        matches['CORE-NAME'] = end
        if value not in C_BASE_EXCLUDED:
            matches['C-BASE'] = end
    elif value.startswith('`'):
        matches['CORE-NAME'] = end
    return matches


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
                raise SourceError(pos, f'unterminated block comment at offset {pos}')
            if word == '>>':
                # The same spelling closes nested type arguments or shifts.
                yield Token(first, pos, 'literal', '>')
                yield Token(first, pos + 1, 'shift-tail', '>')
                continue
            if word.startswith('"'):
                kind = string_kind(word, pos)
            elif re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', word) and word not in self.keywords:
                kind = 'IDENT'
            elif re.fullmatch(r'0x[0-9A-Fa-f_]+|[0-9][0-9_]*', word):
                kind = 'INT'
            elif word[0].isdigit():
                kind = 'FLOAT'
            else:
                kind = 'literal'
            yield Token(first, pos, kind, word)

    def lex(self, source):
        return [(token.kind, token.text) for token in self.located(source)]

    def check_example(self, source, name, first_line=1):
        """Locate syntax errors in a source file or an embedded example."""
        try:
            return self.accepts(source)
        except SourceError as error:
            line = first_line + source.count('\n', 0, error.offset)
            column = error.offset - source.rfind('\n', 0, error.offset)
            raise ValueError(f'{name}:{line}:{column}: {error}') from error

    def accepts(self, source):
        """Earley recognition over the EBNF and located tokens."""
        tokens = list(self.located(source))
        head = [token.text for token in tokens[:2]]
        braced = head[:1] == ['module'] or head == ['frame', 'module']
        words = tokens if braced else layout(tokens)
        queues = [[] for _ in range(len(words) + 1)]
        queues[0].append(('@start', ('program',), 0, 0))
        waiting = []
        processed = 0
        for position, pending in enumerate(queues):
            # Only parents waiting for a nonterminal outlive their chart.
            chart = set()
            parents = defaultdict(list)
            waiting.append(parents)
            if not pending:
                continue
            furthest = position
            offset = words[position].offset if position < len(words) else len(source)
            matches = terminals(words, position) if position < len(words) else {}

            while pending:
                state = pending.pop()
                if state in chart:
                    continue
                chart.add(state)
                processed += 1
                if processed > 1_000_000:
                    raise SourceError(offset, 'spec grammar probe exceeded its state budget')
                lhs, rhs, dot, origin = state
                if dot == len(rhs):
                    if origin < position:
                        pending.extend(waiting[origin].get(lhs, ()))
                    continue
                symbol = rhs[dot]
                if symbol in self.rules:
                    if symbol not in parents:
                        for body in self.rules[symbol]:
                            pending.append((symbol, body, 0, position))
                    continuation = (lhs, rhs, dot + 1, origin)
                    parents[symbol].append(continuation)
                    # Complete empty productions here, even if the parent
                    # appeared after the empty production finished.
                    if symbol in self.nullable:
                        pending.append(continuation)
                elif symbol in matches:
                    queues[matches[symbol]].append((lhs, rhs, dot + 1, origin))
        if ('@start', ('program',), 1, 0) not in chart:
            near = [(token.kind, token.text) for token in words[furthest:furthest+4]]
            raise SourceError(offset, f'Surface candidate syntax rejected near token {furthest}: {near}')
        return {'tokens': len(words), 'states': processed}
