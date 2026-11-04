"""Source transformations shared by independent order tests."""
from surface.compiler.frontend import Parser


def reverse_functions(source):
    parser = Parser(source); _, _, functions = parser.parse()
    lines = [0, *[i+1 for i,c in enumerate(source) if c == '\n']]
    starts = []
    for fn in functions.values():
        index = next(i for i,t in enumerate(parser.tokens) if t is fn.token)
        token = parser.tokens[index - int(fn.public)]
        starts.append(lines[token.line-1]+token.column-1)
    chunks = [source[a:b] for a,b in zip(starts, starts[1:]+[len(source)])]
    return source[:starts[0]]+'\n'.join(reversed(chunks))

