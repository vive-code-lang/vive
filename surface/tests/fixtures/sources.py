"""Load authored source fixtures and transform declaration order."""
from importlib.util import module_from_spec, spec_from_file_location

from surface.tests.native import parse


def load_fixture(name, path):
    """Load a packet's source generator without adding its directory to sys.path."""
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def reverse_functions(source):
    functions = [d for d in parse(source)['declarations'] if d['kind'] == 'function']
    lines = [0, *[i+1 for i,c in enumerate(source) if c == '\n']]
    starts = [lines[t['line']-1]+t['column']-1 for t in (fn['span'][0] for fn in functions)]
    chunks = [source[a:b] for a,b in zip(starts, starts[1:]+[len(source)])]
    return source[:starts[0]]+'\n'.join(reversed(chunks))
