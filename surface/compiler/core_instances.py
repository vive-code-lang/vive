"""Closed private instances of checked Core declarations.

This projection grants no execution authority. Core still admits the emitted
call. Surface source admission and its resource identities remain separate.
"""
from dataclasses import dataclass
import re

from .core_calls import CoreLibrary, borrowed, scoped


WORD = {'kind': 'word'}
NAME = re.compile(r'[A-Za-z_][A-Za-z_0-9]*\Z')


@dataclass(frozen=True)
class Instance:
    library: CoreLibrary
    procedure: dict
    callee: str

    def owner_type(self):
        owners = [f for f in self.procedure['formals'] if f['ty'] != WORD]
        if len(owners) != 1 or borrowed(owners[0]):
            raise ValueError('explicit instance requires exactly one unborrowed owner')
        ty = owners[0]['ty']
        if ty == {'kind': 'buffer', 'element': WORD}:
            return ty, 'buffer<word>'
        if ty.get('kind') != 'nominal':
            raise ValueError('explicit owner requires a word buffer or opaque ordinary nominal')
        nominal = next((n for n in self.library.interface['nominals']
                        if n['name'] == ty.get('name')), None)
        args = ty.get('arguments')
        if (nominal is None or nominal['hostOwned'] or nominal['constructible'] or
                scoped(nominal) or not NAME.fullmatch(nominal['name']) or
                not isinstance(args, list) or len(args) != len(nominal['params']) or
                any(arg != WORD for arg in args)):
            raise ValueError('explicit owner requires a closed unanchored ordinary nominal')
        suffix = '<' + ','.join('word' for _ in args) + '>' if args else ''
        return ty, nominal['name'] + suffix

    def terminal_type(self):
        ty, spelling = self.owner_type()
        live = [f for f in self.procedure['formals'] if f['entry']]
        if (len(live) != 1 or live[0]['ty'] != ty or
                live[0]['ok'] or live[0]['err']):
            raise ValueError('selected finalizer must consume its sole live owner on both exits')
        return ty, spelling


def select(library, name, arguments):
    """Substitute explicit words only; preserve occupancy and dependency facts."""
    if not NAME.fullmatch(name) or name == 'surface_export':
        raise ValueError('invalid or reserved Core target')
    proc = next((p for p in library.interface['procedures'] if p['name'] == name), None)
    if proc is None:
        raise ValueError(f'{name}: no public Core procedure with this name')
    if proc['keyParams'] or proc['orderParams']:
        raise ValueError(f'{name}: constrained instances are outside the explicit profile')
    if proc.get('finiteDomains', {}) != {}:
        raise ValueError(f'{name}: finite-domain families require a separately admitted type profile')
    if len(arguments) != len(proc['params']) or any(arg != 'word' for arg in arguments):
        raise ValueError(f'{name}: supply exactly its explicit Core word type arguments')
    if len(set(proc['params'])) != len(proc['params']):
        raise ValueError(f'{name}: duplicate checked type parameters')

    def close(ty):
        if ty == WORD:
            return dict(WORD)
        if ty.get('kind') == 'parameter' and set(ty) == {'kind', 'name'}:
            if ty['name'] not in proc['params']:
                raise ValueError(f'{name}: unresolved checked type parameter')
            return dict(WORD)
        if ty.get('kind') == 'buffer' and set(ty) == {'kind', 'element'}:
            return {'kind': 'buffer', 'element': close(ty['element'])}
        if ty.get('kind') == 'nominal' and set(ty) == {'kind', 'name', 'arguments'}:
            if not NAME.fullmatch(ty['name']) or not isinstance(ty['arguments'], list):
                raise ValueError(f'{name}: malformed checked nominal type')
            return {'kind': 'nominal', 'name': ty['name'],
                    'arguments': [close(arg) for arg in ty['arguments']]}
        raise ValueError(f'{name}: unsupported checked instance type')

    projected = {**proc, 'params': [],
                 'formals': [{**formal, 'ty': close(formal['ty'])} for formal in proc['formals']]}
    view = CoreLibrary(library.path, {**library.interface, 'procedures': [projected]})
    view.import_path = library.import_path
    callee = name + ('<' + ','.join(arguments) + '>' if arguments else '')
    return Instance(view, projected, callee)
