"""Offline operation-context candidates; not a public tool or behavior summary."""
from copy import deepcopy
from surface.tools.core_declarations import select_declarations as select


TABLE_LEGEND = ('Each formals table has keys and rows. Zip keys with each row to '
                'recover the original formal object, preserving row order. '
                'Ordinary arrays are unchanged; missing fields are not null.')
LIMITS = ('Checked ordinary custody declarations only. No event authentication, '
          'fault freedom, disposal policy, host grant or behavior equivalence is inferred. '
          'Provider implementation and independent tests remain separate evidence.')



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
