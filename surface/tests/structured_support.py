"""Source and type observations used by the structured Surface fixtures."""
from pathlib import Path
from tempfile import TemporaryDirectory
from weakref import finalize

from surface.tests.native import load, parse, request


def project(files, library=None, profile='readonly-bytes'):
    directory = TemporaryDirectory()
    try:
        root = Path(directory.name)
        for name, source in files.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source)
        program = load(root / 'source.vive', library, source_profile=profile)
    except BaseException:
        directory.cleanup()
        raise
    # Further queries on the returned program read this same file graph.
    finalize(program, directory.cleanup)
    return program


def graph_sources(program):
    fields = program.fields
    if fields['path'] == '<source>':
        return {'<source>': fields['source']}
    graph = request('authoring-graph', **fields)
    return {row['logical']: row['source'] for row in graph['files']}


def trees(program):
    return [parse(text, path=name) for name, text in graph_sources(program).items()]


def nodes(value):
    if isinstance(value, list):
        for item in value:
            yield from nodes(item)
    elif isinstance(value, dict):
        if 'kind' in value:
            yield value
        for item in value.values():
            yield from nodes(item)


def count_nodes(program):
    return [node for tree in trees(program) for node in nodes(tree)
            if node['kind'] == 'count']


def resource_finalizer(program, qualified_name):
    module, _, name = qualified_name.rpartition('.')
    for tree in trees(program):
        if tree['module']['text'] == module:
            for declaration in tree['declarations']:
                if declaration['kind'] == 'resource' and declaration['name']['text'] == name:
                    return module + '.' + declaration['finalizer']['text']
    raise KeyError(qualified_name)


def type_name(ty):
    if isinstance(ty, dict) and 'Result' in ty:
        return 'Result[' + ','.join(map(type_name, ty['Result'])) + ']'
    return ty
