"""Closed checked call metadata shared by bounded binding profiles.

This projection is not authority to construct, borrow, dispose or call a host.
Each profile still checks its types, access, origins, effects and custody rules;
Core admits the emitted program.
"""
from dataclasses import dataclass
import re

NAME = re.compile(r'[A-Za-z_][A-Za-z_0-9]*\Z')
WORD = {'kind': 'word'}
ROOT_VIEW = {'kind': 'slice', 'element': WORD}


def closed_type(ty):
    """Render already-checked closed types without dropping type arguments."""
    if ty == WORD:
        return 'word'
    if ty == ROOT_VIEW:
        return 'slice<word>'
    if ty == {'kind': 'buffer', 'element': WORD}:
        return 'buffer<word>'
    if (set(ty) == {'kind', 'name', 'arguments'} and ty['kind'] == 'nominal'
            and NAME.fullmatch(ty['name']) and isinstance(ty['arguments'], list)):
        arguments = tuple(closed_type(arg) for arg in ty['arguments'])
        return ty['name'] + ('<' + ','.join(arguments) + '>' if arguments else '')
    raise ValueError('operation plans require closed word/view/buffer/nominal types')


@dataclass(frozen=True)
class Formal:
    name: str
    core_type: str
    anchor: str | None
    entry: bool
    ok: bool
    err: bool


@dataclass(frozen=True)
class Signature:
    procedure: str
    formals: tuple[Formal, ...]

    def roles(self, exit):
        if exit not in ('entry', 'ok', 'err'):
            raise ValueError('unknown occupancy edge')
        return tuple(f.name for f in self.formals if getattr(f, exit))
