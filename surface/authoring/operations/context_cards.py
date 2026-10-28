"""Offline operation-context candidates; not a public tool or behavior summary."""
from copy import deepcopy
from types import SimpleNamespace

from surface.compiler.operation_calls import project


TABLE_LEGEND = ('Each formals table has keys and rows. Zip keys with each row to '
                'recover the original formal object, preserving row order. '
                'Ordinary arrays are unchanged; missing fields are not null.')
LIMITS = ('Checked ordinary custody declarations only. No event authentication, '
          'fault freedom, disposal policy, host grant or behavior equivalence is inferred. '
          'Provider implementation and independent tests remain separate evidence.')


def nominal_names(value):
    if isinstance(value, dict):
        if value.get('kind') == 'nominal':
            yield value['name']
        for child in value.values():
            yield from nominal_names(child)
    elif isinstance(value, list):
        for child in value:
            yield from nominal_names(child)


def select(interface, names):
    """Retain exact selected declarations and their transitive nominal closure."""
    names = tuple(names)
    if not names or len(set(names)) != len(names):
        raise ValueError('select distinct public operations')
    for name in names:
        # This experiment uses the existing, deliberately narrow operation profile.
        # This check is not a substitute for the original Core query/admission.
        project(SimpleNamespace(interface=interface), name)
    procedures = [p for p in interface['procedures'] if p['name'] in names]
    declarations = {}
    for nominal in interface['nominals']:
        if nominal['name'] in declarations:
            raise ValueError('ambiguous nominal declaration')
        declarations[nominal['name']] = nominal
    pending, used = set(nominal_names(procedures)), set()
    while pending:
        name = pending.pop()
        if name not in declarations:
            raise ValueError('missing nominal declaration: '+name)
        used.add(name)
        pending.update(set(nominal_names(declarations[name])) - used)
    result = deepcopy(interface)
    result['procedures'] = deepcopy(procedures)
    result['nominals'] = [deepcopy(n) for n in interface['nominals'] if n['name'] in used]
    return result


def tabulate(interface):
    """Lossless candidate encoding of repeated formal keys, with no fact defaults."""
    result = deepcopy(interface)
    for procedure in result['procedures']:
        formals = procedure['formals']
        if formals and all(list(f) == list(formals[0]) for f in formals):
            keys = list(formals[0])
            procedure['formals'] = dict(keys=keys, rows=[[f[k] for k in keys] for f in formals])
    return result


def untabulate(interface):
    result = deepcopy(interface)
    for procedure in result['procedures']:
        table = procedure['formals']
        if isinstance(table, dict):
            keys, rows = table['keys'], table['rows']
            if len(set(keys)) != len(keys) or any(len(row) != len(keys) for row in rows):
                raise ValueError('malformed formal table')
            procedure['formals'] = [dict(zip(keys, row)) for row in rows]
    return result
