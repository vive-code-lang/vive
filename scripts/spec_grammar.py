#!/usr/bin/env python3
"""EBNF/reference-example syntax probe. This does not type-check or lower Surface."""
from collections import defaultdict
import ast
import re
from typing import NamedTuple

EXTERNAL = {'IDENT', 'INT', 'FLOAT', 'STRING', 'BYTE-STRING', 'TABLE-WORD', 'BE-QUOTED-BYTES',
            'CORE-NAME', 'FRAME-NAME', 'FRAME-TAIL', 'C-BASE', 'GROUP-NAME', 'GROUP-TAIL', 'FRAGMENT-TOKEN', 'NEWLINE', 'INDENT', 'DEDENT',
            'BOUND-NAME'}  # The paired reader resolves this class in the lexical scope.
GROUP_PREFIXES = {'read', 'order', 'repr', 'align', 'allocator', 'anchored', 'paired', 'vtable'}
C_BASE_EXCLUDED = {
    'auto', 'break', 'case', 'const', 'continue', 'default', 'do', 'else', 'enum', 'extern',
    'for', 'goto', 'if', 'inline', 'register', 'restrict', 'return', 'sizeof', 'static',
    'struct', 'switch', 'typedef', 'union', 'volatile', 'while', '_Alignas', '_Alignof',
    '_Atomic', '_Bool', '_Complex', '_Generic', '_Imaginary', '_Noreturn', '_Static_assert', '_Thread_local',
}
IDENT = re.compile(r'[A-Za-z_][A-Za-z_0-9]*')
GROUP = re.compile(r'[A-Za-z_][A-Za-z_0-9-]*')
DIGITS = r'[0-9](?:_?[0-9])*'
EXPONENT = rf'[eE][+-]?{DIGITS}'
META = re.compile(
    r'(?P<skip>\s+|\(\*[\s\S]*?\*\))'
    rf'|"(?:[^"\\]|\\.)*"|{GROUP.pattern}'
    r'|[=;,|{}\[\]()]'
)
SOURCE = re.compile(
    r'(?P<skip>\s+|#[^\n]*|//[^\n]*|/\*[\s\S]*?\*/)'
    r'|(?P<quoted>(?:be?)?"(?:[^"\\\n]|\\(?:["\\nrt0]|x[0-9A-Fa-f]{2}|u\{[0-9A-Fa-f]+\}))*")'
    rf'|(?P<FLOAT>{DIGITS}(?:\.{DIGITS}(?:{EXPONENT})?|{EXPONENT}))'
    r'|(?P<hexword>0X[0-9A-Fa-f]+)'
    rf'|(?P<INT>0x[0-9A-Fa-f](?:_?[0-9A-Fa-f])*|0b[01](?:_?[01])*|{DIGITS})'
    rf'|(?P<IDENT>{IDENT.pattern})'
    r'|(?P<literal>`(?:[^`\\\n]|\\[^\n])*`|@|\+%|-%|\*%|:=|::|->|=>|<<%|>>%|<<|>>|<=|>=|==|!=|&&|\|\||\.\.=?'
    r'|[{}()\[\];:,.+*/%!=<>?&^~|\-])'
)


class SourceError(ValueError):
    def __init__(self, offset, message):
        super().__init__(message)
        self.offset = offset

    def at(self, source, name, first_line=1):
        line = first_line + source.count('\n', 0, self.offset)
        column = self.offset - source.rfind('\n', 0, self.offset)
        return ValueError(f'{name}:{line}:{column}: {self}')


class Token(NamedTuple):
    line_start: int
    offset: int
    kind: str
    text: str

    def newline(self):
        return Token(self.line_start, self.offset + len(self.text), 'NEWLINE', '')


def string_kind(word, offset):
    """Classify a quoted spelling after SOURCE checks each escape's shape."""
    binary = word.startswith('b')
    for digits, escape in re.findall(r'\\(?:u\{([0-9A-Fa-f]+)\}|(.))', word):
        if digits:
            if binary:
                raise SourceError(offset, 'Unicode escape in byte literal')
            scalar = int(digits, 16)
            if scalar > 0x10FFFF or 0xD800 <= scalar <= 0xDFFF:
                raise SourceError(offset, 'invalid Unicode scalar in source string')
        elif escape == 'x' and not binary:
            raise SourceError(offset, 'byte escape in text literal')
    if word.startswith('be'):
        return 'BE-QUOTED-BYTES'
    return 'BYTE-STRING' if binary else 'quoted'


def pieces(pattern, text):
    at = 0
    while at < len(text):
        match = pattern.match(text, at)
        if not match:
            raise SourceError(at, f'unrecognized token at offset {at}: {text[at:at+24]!r}')
        yield at, match.lastgroup, match.group()
        at = match.end()


def table_start(tokens, index):
    head = tokens[index]
    if head.text != 'static' or index + 1 == len(tokens) or tokens[index + 1].text not in ('for', 'expand'):
        return False
    depth = 0
    for i in range(index + 1, len(tokens)):
        left, right = tokens[i - 1], tokens[i]
        depth += (left.text == '(') - (left.text == ')')
        if not depth and left.line_start != right.line_start:
            break
        if not depth and i > index + 3 and left.text == 'in' and right.text == '[':
            return True
    return False


def layout(tokens):
    words, levels = [], [0]
    table = False
    depth = 0
    for index, token in enumerate(tokens):
        if not depth and (not index or token.line_start != tokens[index-1].line_start):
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
        if not table:
            if token.text == '(':
                depth += 1
            elif token.text == ')':
                depth = max(0, depth - 1)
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
    if kind in ('INT', 'hexword'):
        number = value.replace('_', '')
        if number.startswith(('0x', '0X', '0b')):
            fits = len(number[2:].lstrip('0')) <= (64 if number.startswith('0b') else 16)
        else:
            digits = number.lstrip('0')
            fits = (len(digits), digits) <= (20, '18446744073709551615')
        if fits:
            matches['TABLE-WORD'] = end
    if kind not in ('NEWLINE', 'INDENT', 'DEDENT') and value not in (';', '(', ')', '[', ']', '{', '}'):
        matches['FRAGMENT-TOKEN'] = end
    name = value[1:-1] if value.startswith('`') else value
    if GROUP.fullmatch(name) and value != 'derive':
        matches['GROUP-TAIL'] = end
        if value not in GROUP_PREFIXES:
            matches['GROUP-NAME'] = end
    if position and words[position-1].offset + len(words[position-1].text) == words[position].offset:
        if re.fullmatch(r'[A-Za-z_0-9-]+', value):
            matches['FRAME-TAIL'] = end
    if IDENT.fullmatch(value):
        matches['CORE-NAME'] = matches['FRAME-NAME'] = end
        if value not in C_BASE_EXCLUDED:
            matches['C-BASE'] = end
    elif value.startswith('`'):
        matches['CORE-NAME'] = end
    return matches


class Productions:
    """Read EBNF with one token of lookahead and name its groups."""

    def __init__(self, text):
        self.tokens = ((at, word) for at, kind, word in pieces(META, text) if kind != 'skip')
        self.end = (len(text), None)
        self.offset, self.word = next(self.tokens, self.end)
        self.rules = {}
        self.repeated = set()
        self.references = {}
        self.serial = 0

    def read(self):
        while self.word is not None:
            at = self.offset
            name = self.take()
            if not GROUP.fullmatch(name) or name in self.rules:
                raise SourceError(at, f'invalid or duplicate grammar production: {name}')
            self.take('=')
            self.rules[name] = self.expression()
            self.take(';')
        missing = self.references.keys() - self.rules.keys() - EXTERNAL
        if missing:
            at = min(self.references[name] for name in missing)
            raise SourceError(at, f'undefined grammar productions: {sorted(missing)}')
        if 'program' not in self.rules:
            raise SourceError(self.offset, 'grammar needs a program production')
        return self.rules, self.repeated

    def take(self, expected=None):
        value = self.word
        if value is None:
            raise SourceError(self.offset, 'incomplete EBNF')
        if expected and value != expected:
            raise SourceError(self.offset, f'expected {expected!r}, got {value!r}')
        self.offset, self.word = next(self.tokens, self.end)
        return value

    def expression(self):
        alternatives = [self.sequence()]
        while self.word == '|':
            self.take()
            alternatives.append(self.sequence())
        return alternatives

    def sequence(self):
        result = [self.factor()]
        while self.word == ',':
            self.take()
            result.append(self.factor())
        return tuple(result)

    def factor(self):
        at = self.offset
        token = self.take()
        if token.startswith('"'):
            try:
                return ('literal', ast.literal_eval(token))
            except SyntaxError as error:
                raise SourceError(at, f'invalid grammar literal: {token}') from error
        if token in ('[', '{', '('):
            alternatives = self.expression()
            self.take({'[': ']', '{': '}', '(': ')'}[token])
            self.serial += 1
            name = f'@group{self.serial}'
            if token == '[':
                alternatives.append(())
            elif token == '{':
                self.repeated.add(name)
            self.rules[name] = alternatives
            return name
        if not GROUP.fullmatch(token):
            raise SourceError(at, f'invalid EBNF factor: {token}')
        self.references.setdefault(token, at)
        return token


class Grammar:
    def __init__(self, text, name='EBNF'):
        try:
            self.rules, self.repeated = Productions(text).read()
        except SourceError as error:
            raise error.at(text, name) from error
        # S-LEX-001 lists one quoted word per alternative for IDENT.
        self.keywords = {word for ((_, word),) in self.rules.get('reserved-word', ())}
        self.nullable = self.repeated.copy()
        while True:
            prior = len(self.nullable)
            for lhs, alternatives in self.rules.items():
                if lhs not in self.nullable and any(all(s in self.nullable for s in rhs) for rhs in alternatives):
                    self.nullable.add(lhs)
            if len(self.nullable) == prior:
                break

    def located(self, source):
        first = 0
        margin = True
        tab = None
        for pos, kind, word in pieces(SOURCE, source):
            if kind == 'skip':
                newline = word.rfind('\n')
                if newline >= 0:
                    first = pos + newline + 1
                    margin, tab = True, None
                if margin and tab is None and word[0].isspace():
                    offset = word.find('\t', newline + 1)
                    if offset >= 0:
                        tab = pos + offset
                continue
            if tab is not None:
                raise SourceError(tab, 'use spaces, not tabs, for indentation')
            margin = False
            if word == '/' and source.startswith('/*', pos):
                raise SourceError(pos, f'unterminated block comment at offset {pos}')
            if word == '>>':
                # The same spelling closes nested type arguments or shifts.
                yield Token(first, pos, 'literal', '>')
                yield Token(first, pos + 1, 'shift-tail', '>')
                continue
            if kind == 'quoted':
                kind = string_kind(word, pos)
            elif kind == 'IDENT' and word in self.keywords:
                kind = 'literal'
            yield Token(first, pos, kind, word)

    def lex(self, source):
        return [(token.kind, token.text) for token in self.located(source)]

    def check_example(self, source, name, first_line=1):
        """Locate syntax errors in a source file or an embedded example."""
        try:
            return self.accepts(source)
        except SourceError as error:
            raise error.at(source, name, first_line) from error

    def accepts(self, source):
        """Earley recognition over the EBNF and located tokens."""
        words = layout(list(self.located(source)))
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
                    # After one item of a repetition, resume at the same
                    # dot. Its nullable edge exits the loop at any position.
                    parents[symbol].append(state if symbol in self.repeated else continuation)
                    # Complete empty productions here, even if the parent
                    # appeared after the empty production finished.
                    if symbol in self.nullable:
                        pending.append(continuation)
                elif symbol in matches:
                    queues[matches[symbol]].append((lhs, rhs, dot + 1, origin))
        if ('@start', ('program',), 1, 0) not in chart:
            near = [(token.kind, token.text) for token in words[furthest:furthest+4]]
            raise SourceError(offset, f'Surface syntax rejected near token {furthest}: {near}')
        return {'tokens': len(words), 'states': processed}
