"""Keep hexadecimal escapes as exact bytes, including embedded zeroes."""
import re


def rewrite(src):
    for i, token in enumerate(src.tokens):
        if not token.text.startswith('"') or r'\x' not in token.text:
            continue
        if i and src.tokens[i - 1].end == token.start and src.tokens[i - 1].text == 'be':
            continue
        if 'x' in re.findall(r'\\(.)', token.text):
            src.replace(token.start, token.end, 'b' + token.text)
