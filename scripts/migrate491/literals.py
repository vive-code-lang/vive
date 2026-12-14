"""Retain exact draft byte escapes."""
from itertools import pairwise
import re

from .products import declarations, literal_table


def _packed_prefixes(src):
    """A prefixed quote in an admitted integer table was a big-endian cell."""
    for row, k, body in declarations(src, {"table"}):
        if not literal_table(row, k):
            continue
        for cells in body[:-1]:
            start = cells[0].start
            for left, token in pairwise(cells):
                if left.end != token.start:
                    start = token.start
                elif token.text.startswith('"'):
                    yield token.start, start


def rewrite(src):
    packed = {} if src.braced else dict(_packed_prefixes(src))
    for i, token in enumerate(src.tokens):
        if not token.text.startswith('"'):
            continue
        if token.start in packed:
            start = packed[token.start]
            if src.text[start:token.start] != "be":
                src.replace(start, token.start, "be")
            continue
        # In a draft template call, two arguments could touch.
        if i and src.tokens[i - 1].end == token.start and src.tokens[i - 1].text.isidentifier():
            src.replace(token.start, token.start, " ")
        if r'\x' not in token.text:
            continue
        if 'x' in re.findall(r'\\(.)', token.text):
            src.replace(token.start, token.end, 'b' + token.text)
