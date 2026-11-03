"""Bounded exact-view plans for private terminal units and whole-call forwarding.

Preserve complete checked Core exits and root identities. This projection grants
no construction, disposal, fault-freedom or host authority; emitted source must
still pass Core admission. Pending cleanup cannot be inferred from this plan.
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


@dataclass(frozen=True, eq=False)
class Slot:
    """One lexical slot identity; equal names/types do not merge two views."""
    name: str
    core_type: str
    anchor: 'Slot | None' = None


@dataclass(frozen=True)
class Formal:
    name: str
    core_type: str
    anchor: str | None
    entry: bool
    ok: bool
    err: bool


@dataclass(frozen=True)
class BoundOperation:
    plan: 'Operation'
    slots: tuple[Slot, ...]

    def advance(self, live, outcome):
        """Project one ordinary exit; leave unrelated caller obligations live."""
        if outcome not in ('ok', 'err'):
            raise ValueError('only an ordinary checked exit can advance custody')
        live = frozenset(live)
        for formal, slot in zip(self.plan.formals, self.slots):
            if (slot in live) != formal.entry:
                raise ValueError(f'{formal.name}: actual entry occupancy disagrees')
        after = (live - frozenset(self.slots)) | frozenset(
            slot for formal, slot in zip(self.plan.formals, self.slots) if getattr(formal, outcome))
        if any(slot.anchor is not None and slot.anchor not in after for slot in after):
            raise ValueError('ordinary exit would abandon an exact live view')
        return after


@dataclass(frozen=True)
class Operation:
    procedure: str
    formals: tuple[Formal, ...]
    root: str

    def roles(self, exit):
        if exit not in ('entry', 'ok', 'err'):
            raise ValueError('unknown occupancy edge')
        return tuple(f.name for f in self.formals if getattr(f, exit))

    def boundary_fields(self):
        """Public role metadata and the occupied slots on each ordinary exit."""
        return dict(roles=[dict(name=f.name, core_type=f.core_type, anchor=f.anchor,
                                entry=f.entry, ok=f.ok, err=f.err) for f in self.formals],
                    ordinary_exits={edge: list(self.roles(edge)) for edge in ('ok', 'err')})

    def bind(self, actuals):
        if set(actuals) != {f.name for f in self.formals}:
            raise ValueError('bind every formal role exactly once')
        slots = tuple(actuals[f.name] for f in self.formals)
        if len(set(slots)) != len(slots):
            raise ValueError('operation roles require distinct actual slots')
        for formal, slot in zip(self.formals, slots):
            if slot.core_type != formal.core_type:
                raise ValueError(f'{formal.name}: exact closed type differs')
            root = actuals[formal.anchor] if formal.anchor is not None else None
            if slot.anchor is not root:
                raise ValueError(f'{formal.name}: belongs to a different exact view')
        return BoundOperation(self, slots)


def project(library, name):
    """Select one public, closed operation with one retained slice<word> root."""
    if not NAME.fullmatch(name):
        raise ValueError('invalid Core operation name')
    procedures = [p for p in library.interface['procedures'] if p['name'] == name]
    if len(procedures) != 1:
        raise ValueError('operation must have exactly one public declaration')
    proc = procedures[0]
    if (any(proc[k] for k in ('params', 'keyParams', 'orderParams'))
            or proc.get('finiteDomains', {}) != {}):
        raise ValueError('generic or constrained operations need a separate profile')
    source = proc['formals']
    names = [f['name'] for f in source]
    if len(set(names)) != len(names) or any(not NAME.fullmatch(n) for n in names):
        raise ValueError('operation formal names must be unique identifiers')
    roots = [f for f in source if f['ty'] == ROOT_VIEW]
    if len(roots) != 1:
        raise ValueError('operation requires one exact retained word-slice root')
    root = roots[0]['name']
    if any(roots[0][edge] is not True for edge in ('entry', 'ok', 'err')):
        raise ValueError('the exact root must remain live on both ordinary exits')
    formals = []
    for field in source:
        if any(type(field[edge]) is not bool for edge in ('entry', 'ok', 'err')):
            raise ValueError('operation occupancy facts must be Boolean')
        if any(field.get(k) is not None for k in ('loanFromAny', 'pairedFrom')):
            raise ValueError('alternative/paired dependencies need a separate profile')
        ty, anchor = field['ty'], field.get('loanFrom')
        spelling = closed_type(ty)
        if ty.get('kind') == 'nominal':
            declarations = [n for n in library.interface['nominals'] if n['name'] == ty['name']]
            if len(declarations) != 1:
                raise ValueError('operation nominal must have one checked declaration')
            nominal = declarations[0]
            if (nominal['hostOwned'] or nominal['constructible'] or nominal.get('fields')
                    or len(nominal['params']) != len(ty['arguments'])
                    or nominal.get('anchor') != ROOT_VIEW or nominal.get('anchorView') != ROOT_VIEW
                    or any(nominal.get(k) is not None for k in ('pairedRoots', 'anchorField'))):
                raise ValueError('operation requires an opaque ordinary direct-view nominal')
            if anchor != root:
                raise ValueError('operation nominal must depend on the exact retained root')
        elif anchor is not None:
            raise ValueError('only opaque positions carry dependencies in this profile')
        formals.append(Formal(field['name'], spelling, anchor,
                              field['entry'], field['ok'], field['err']))
    return Operation(name, tuple(formals), root)
