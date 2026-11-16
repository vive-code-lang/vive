"""Source transformations shared by independent order tests."""
from surface.tests.native import parse


def reverse_functions(source):
    functions = [d for d in parse(source)['declarations'] if d['kind'] == 'function']
    lines = [0, *[i+1 for i,c in enumerate(source) if c == '\n']]
    starts = [lines[t['line']-1]+t['column']-1 for t in (fn['span'][0] for fn in functions)]
    chunks = [source[a:b] for a,b in zip(starts, starts[1:]+[len(source)])]
    return source[:starts[0]]+'\n'.join(reversed(chunks))
