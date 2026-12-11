"""Independent frames for direct vector and deque clients."""
from copy import deepcopy
from pathlib import Path

from surface.tests.fixtures.frames import formal, procedure
from surface.tests.native import Provider

ROOT = Path(__file__).resolve().parents[3]


def provider(deque=False):
    parameter = {'kind': 'parameter', 'name': 'T'}
    owner = (dict(kind='nominal', name='Deque', arguments=[parameter]) if deque else
             dict(kind='buffer', element=parameter))
    word = {'kind': 'word'}
    names = ('deque_init', 'deque_push_back', 'deque_pop_front', 'deque_drop') if deque else (
        'vector_init', 'vector_push', 'vector_pop', 'vector_drop')
    shapes = [
        [formal('vec', owner, (False, True, False)), formal('cap', word, (True, True, True))],
        [formal('vec', owner, (True, True, True)), formal('item', parameter, (True, False, True))],
        [formal('vec', owner, (True, True, True)), formal('item', parameter, (False, True, False))],
        [formal('vec', owner, (True, False, False))],
    ]
    procedures = [procedure(name, shape, ['T']) for name, shape in zip(names, shapes)]
    nominals = []
    if deque:
        nominals.append(dict(name='Deque', params=['T'], resource=True, hostOwned=False,
                             constructible=False, fields=[]))
    else:
        nonterminal = deepcopy(procedures[-1])
        nonterminal['name'] = 'vector_release_empty'
        nonterminal['formals'][0]['err'] = True
        procedures.append(nonterminal)
    source = 'owned_deque.vive' if deque else 'owned_vector.vive'
    return Provider(ROOT / 'core/std' / source, dict(nominals=nominals, procedures=procedures))
