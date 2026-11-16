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


def project(procedure):
    """Retain one closed declared frame without selecting a binding policy."""
    if any(procedure[k] for k in ('params', 'keyParams', 'orderParams')):
        raise ValueError('generic call roles require a separate profile')
    fields = procedure['formals']
    names = [f['name'] for f in fields]
    if len(set(names)) != len(names) or any(not NAME.fullmatch(n) for n in names):
        raise ValueError('call formal names must be unique identifiers')
    roles = []
    for field in fields:
        if any(type(field[edge]) is not bool for edge in ('entry', 'ok', 'err')):
            raise ValueError('call occupancy facts must be Boolean')
        if any(field.get(k) is not None for k in ('loanFromAny', 'pairedFrom')):
            raise ValueError('alternative/paired dependencies need a separate profile')
        anchor = field.get('loanFrom')
        if anchor is not None and anchor not in names:
            raise ValueError('call anchor must name a declared formal')
        roles.append(Formal(field['name'], closed_type(field['ty']), anchor,
                            field['entry'], field['ok'], field['err']))
    return Signature(procedure['name'], tuple(roles))


def consuming_input(procedure, parameters, declarations, owner_inputs):
    """Select one explicit ordinary take plus retained word snapshots.

    Exact nominal declaration checks remain separate from role occupancy. This
    bounded profile grants no borrowed/host/generic input or retained-error owner.
    """
    signature = project(procedure)
    if len(owner_inputs) != 1 or procedure.get('finiteDomains', {}):
        raise ValueError('case calls require one unconstrained explicit take input')
    source_name, nominal, mode = owner_inputs[0]
    declaration = next((n for n in declarations if n['name'] == nominal), None)
    if (mode != 'take' or declaration is None or declaration['hostOwned'] or
            declaration['constructible'] or declaration['params'] or
            any(declaration.get(k) is not None for k in ('anchor', 'pairedRoots'))):
        raise ValueError('case input requires an opaque nongeneric ordinary take owner')
    live = [f for f in signature.formals if f.entry]
    owners = [f for f in live if f.core_type != 'word']
    if (len(owners) != 1 or owners[0].core_type != nominal or
            owners[0].ok or owners[0].err or
            any(f.anchor is not None for f in signature.formals)):
        raise ValueError('case input owner must be consumed on both ordinary exits')
    owner = owners[0].name
    if any(not f.ok or not f.err for f in live if f.name != owner):
        raise ValueError('case input words must remain present on both exits')
    if parameters.count(source_name) != 1:
        raise ValueError('declare the case input owner exactly once')
    mapped = tuple(owner if name == source_name else name for name in parameters)
    if len(mapped) != len(set(mapped)) or set(mapped) != set(signature.roles('entry')):
        raise ValueError('case input names must match the checked frame exactly')
    return mapped, owner, signature
